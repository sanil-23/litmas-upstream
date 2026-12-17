"""`three_body_drift`: both checkers accept it, the second says the right words, false ones fail."""

import json
import math
import random
import re
from fractions import Fraction
from typing import Any

import pytest

from totum import certificates
from totum.checker import check
from totum.library import LIBRARY, check_once
from totum.witness import Book

PROGRAM = LIBRARY / "motion/three_body_drift.totum.py"
HEADLINE = "two_motions_of_three_bodies_under_gravity_drift_apart_at_most_like_e"
PAIRS = [(1, 2), (1, 3), (2, 3)]

# One process checks each library program once (`check_once`), and `tests/test_library.py` is in
# this group too, so the 70 seconds that this program takes are paid once by the two files together.
pytestmark = pytest.mark.xdist_group("library")


# ---- Both checkers, and what the second one prints ----


@pytest.fixture(scope="module")
def proofs() -> dict[str, Any]:
    """The proofs that the first checker writes down, as `totum --proofs` does, after it has
    accepted the program with nothing missing. The check is the one that the library tests share."""
    result = check_once(PROGRAM)
    assert result.problems == [] and result.unproved == []
    book = Book()
    for theorem in result.theorems:
        book.add(theorem, str(PROGRAM))
    data: dict[str, Any] = json.loads(json.dumps(book.data()))
    return data


@pytest.fixture(scope="module")
def words(proofs: dict[str, Any]) -> dict[str, list[list[str]]]:
    """What the second checker says that each theorem shows, one list of lines for each result."""
    checked = certificates.check(proofs)
    assert not checked.problems, checked.problems
    return dict(checked.theorems)


@pytest.fixture(scope="module")
def printed(words: dict[str, list[list[str]]]) -> dict[str, Any]:
    """The headline as the second checker prints it: rates, what is fixed, what is assumed."""
    [lines] = words[HEADLINE]
    found: dict[str, Any] = {"rates": {}}
    for line in (one.strip() for one in lines):
        if match := re.fullmatch(r"(\w+) changes at the rate (.*)", line):
            found["rates"][match[1]] = match[2]
        elif line.endswith(" never change"):
            found["fixed"] = {
                name.strip() for name in line.removesuffix(" never change").split(",")
            }
        else:
            for label, word in (
                ("given", "given: "),
                ("every", "at every moment: "),
                ("first", "at first: "),
                ("so", "so, from then on: "),
            ):
                if line.startswith(word):
                    found[label] = line.removeprefix(word)
    return found


def test_both_checkers_accept_it(proofs: dict[str, Any]) -> None:
    assert certificates.check(proofs).problems == []
    names = [one["name"] for one in proofs["theorems"]]
    assert HEADLINE in names
    assert len(names) == len(set(names)) == len(re.findall(r"(?m)^@theorem$", SOURCE)) == 22


def test_no_result_prints_a_comparison_of_numbers_alone(
    words: dict[str, list[list[str]]],
) -> None:
    """A rate that is worked out before it is proved leaves `0 == 0` for the second checker, which
    then re-derives nothing. Refused are `0 == 0`, `0 >= 0`, `0 > 0` and any such comparison with
    no name at all on the left."""
    empty = re.compile(r"so(, from then on)?: [^A-Za-z_]* (==|>=|>) 0")
    for name, shown in words.items():
        for lines in shown:
            assert not any(empty.fullmatch(line.strip()) for line in lines), name


def test_only_the_constants_never_change(printed: dict[str, Any]) -> None:
    """The lengths, the inverse cubes, E, t and all places and velocities move."""
    assert printed["fixed"] == {"G", "m1", "m2", "m3", "w", "L", "delta", "A", "T"}


def test_the_given_says_nothing_of_lengths_or_inverse_cubes(printed: dict[str, Any]) -> None:
    atoms = printed["given"].split(" and ")
    names = set(re.findall(r"[A-Za-z_]\w*", printed["given"])) - {"and"}
    assert names == {"G", "m1", "m2", "m3", "w", "L", "delta", "A", "T"}
    assert len(atoms) == 11  # w^2 = L G M, L delta^3 = 2, and nine numbers above 0


Env = dict[str, Fraction]


def value(expression: str, env: Env) -> Fraction:
    """A polynomial as the second checker prints it, worked out exactly."""
    result = eval(expression, {"__builtins__": {}}, dict(env))
    assert isinstance(result, int | Fraction)
    return Fraction(result)


def some_states(printed: dict[str, Any], count: int = 6) -> list[Env]:
    """Exact states, with a number for every name that the second checker prints."""
    text = " ".join(
        [
            *printed["rates"].values(),
            printed["given"],
            printed["every"],
            printed["first"],
            printed["so"],
            *printed["rates"],
        ]
    )
    names = sorted(set(re.findall(r"[A-Za-z_]\w*", text)))
    chance = random.Random(7)

    def number() -> Fraction:
        return Fraction(chance.choice((-1, 1)) * chance.randint(1, 9), chance.randint(1, 7))

    return [{name: number() for name in names} for _ in range(count)]


def test_the_assumptions_at_every_moment_are_the_definitions_and_the_clock(
    printed: dict[str, Any],
) -> None:
    """For each of the six pairs: l^2 is the squared distance, k l^3 is 1, l is at least delta, and
    k is above 0. Then t >= 0 and T - t >= 0. Nothing else is assumed at every moment."""
    atoms = printed["every"].split(" and ")
    assert len(atoms) == 6 * 4 + 2
    for env in some_states(printed):
        expected: list[tuple[str, Fraction]] = []
        for place, length, cube in (("r", "lr", "kr"), ("u", "lu", "ku")):
            for i, j in PAIRS:
                squared = sum((env[f"{place}{i}{c}"] - env[f"{place}{j}{c}"]) ** 2 for c in "xyz")
                l_, k_ = env[f"{length}{i}{j}"], env[f"{cube}{i}{j}"]
                expected += [
                    ("==", l_**2 - squared),
                    ("==", k_ * l_**3 - 1),
                    (">=", l_ - env["delta"]),
                    (">", k_),
                ]
        expected += [(">=", env["t"]), (">=", env["T"] - env["t"])]
        for atom, (kind, want) in zip(atoms, expected, strict=True):
            match = re.fullmatch(r"(.*?) (==|>=|>) (0)", atom)
            assert match, atom
            assert match[2] == kind, atom
            assert value(match[1], env) == want, atom


def test_the_rates_are_newtons_pull_and_the_clock(printed: dict[str, Any]) -> None:
    """A place changes at its velocity, a velocity at the pull of the others, E at 2 w E, t at 1."""
    for env in some_states(printed):
        for place, speed, cube in (("r", "v", "kr"), ("u", "q", "ku")):
            for i in (1, 2, 3):
                for c in "xyz":
                    got = value(printed["rates"][f"{place}{i}{c}"], env)
                    assert got == env[f"{speed}{i}{c}"]
                    pull = Fraction(0)
                    for j in (1, 2, 3):
                        if j != i:
                            k_ = env[f"{cube}{min(i, j)}{max(i, j)}"]
                            gap = env[f"{place}{j}{c}"] - env[f"{place}{i}{c}"]
                            pull += env["G"] * env[f"m{j}"] * k_ * gap
                    assert value(printed["rates"][f"{speed}{i}{c}"], env) == pull
        assert value(printed["rates"]["E"], env) == 2 * env["w"] * env["E"]
        assert value(printed["rates"]["t"], env) == 1


def test_the_conclusion_and_the_start_say_a_e_minus_g(printed: dict[str, Any]) -> None:
    """g is the sum of m (w^2 |u - r|^2 + |q - v|^2). At first A - g > 0, E = 1 and t = 0. From
    then on A E - g > 0."""
    start = printed["first"].split(" and ")
    assert start[1:] == ["E - 1 == 0", "t == 0"]
    for env in some_states(printed):
        g = Fraction(0)
        for i in (1, 2, 3):
            for c in "xyz":
                rho, nu = env[f"u{i}{c}"] - env[f"r{i}{c}"], env[f"q{i}{c}"] - env[f"v{i}{c}"]
                g += env[f"m{i}"] * (env["w"] ** 2 * rho**2 + nu**2)
        [first_atom] = re.fullmatch(r"(.*) > 0", start[0]).groups()  # type: ignore[union-attr]
        assert value(first_atom, env) == env["A"] - g
        [so_atom] = re.fullmatch(r"(.*) > 0", printed["so"]).groups()  # type: ignore[union-attr]
        assert value(so_atom, env) == env["A"] * env["E"] - g


# ---- The conclusions of the two lemmas that the headline stands on ----


def _the_conclusion(words: dict[str, list[list[str]]], name: str, label: str) -> str:
    """What the second checker prints after `label` for the only result of a theorem."""
    [lines] = words[name]
    [line] = [one for one in lines if one.startswith(label)]
    return line.removeprefix(label)


def test_the_pull_lemma_concludes_that_the_squared_pull_is_below_l_squared_times_the_gap(
    words: dict[str, list[list[str]]],
) -> None:
    """The conclusion is `L^2 |e - d|^2 - |ke e - kd d|^2 >= 0`, at exact states."""
    line = _the_conclusion(words, "the_pull_difference_is_at_most_l_times_the_gap", "so: ")
    expression = line.removesuffix(" >= 0")
    assert expression != line
    chance = random.Random(11)
    for _ in range(8):
        env = {
            name: Fraction(chance.randint(-9, 9), chance.randint(1, 5))
            for name in ("dx", "dy", "dz", "ex", "ey", "ez", "kd", "ke", "L")
        }
        d = [env["dx"], env["dy"], env["dz"]]
        e = [env["ex"], env["ey"], env["ez"]]
        pull = [env["ke"] * x - env["kd"] * y for x, y in zip(e, d, strict=True)]
        want = env["L"] ** 2 * sum((x - y) ** 2 for x, y in zip(e, d, strict=True)) - sum(
            x**2 for x in pull
        )
        assert value(expression, env) == want


def test_the_general_theorem_concludes_a_e_minus_g(words: dict[str, list[list[str]]]) -> None:
    """For any pulls, at first `A - g > 0, E = 1, t = 0`, and from then on `A E - g > 0`, where g
    is the sum of m (w^2 |rho|^2 + |nu|^2). Evaluated at exact states."""
    name = "whatever_the_pulls_two_motions_drift_apart_at_most_like_e"
    first = _the_conclusion(words, name, "at first: ").split(" and ")
    assert first[1:] == ["E - 1 == 0", "t == 0"]
    later = _the_conclusion(words, name, "so, from then on: ")
    chance = random.Random(13)
    for _ in range(8):
        env = {
            n: Fraction(chance.randint(-9, 9), chance.randint(1, 5))
            for n in (
                "A",
                "E",
                "w",
                "m1",
                "m2",
                "m3",
                *(f"{v}{i}{c}" for v in ("rho", "nu") for i in "123" for c in "xyz"),
            )
        }
        g = sum(
            (
                env[f"m{i}"] * (env["w"] ** 2 * env[f"rho{i}{c}"] ** 2 + env[f"nu{i}{c}"] ** 2)
                for i in "123"
                for c in "xyz"
            ),
            Fraction(0),
        )
        assert value(first[0].removesuffix(" > 0"), env) == env["A"] - g
        assert value(later.removesuffix(" > 0"), env) == env["A"] * env["E"] - g


# ---- Four false versions, in exact fractions ----
# These are about the claim, and they do not read the program: each state is computed here from
# Newton's law. The refusals further down tie the claim to the program, as the first checker
# refuses the same four changes in the program itself.

# The first motion has bodies at 0, 21/20 and 100 on a line. The second has them at -1/200, 211/200
# and 100. So the pair 1-2 is 21/20 apart in the first motion and 53/50 in the second. The masses
# are 1, 1 and 1/100, w is 1, and the velocity of the difference is w times the difference of
# places. Then g is 1/10000.
R = [Fraction(0), Fraction(21, 20), Fraction(100)]
U = [Fraction(-1, 200), Fraction(211, 200), Fraction(100)]
U_CLOSE = [Fraction(0), Fraction(1, 10), Fraction(100)]  # its first two bodies are 1/10 apart
MASSES = [Fraction(1), Fraction(1), Fraction(1, 100)]
TOTAL = sum(MASSES, Fraction(0))
W, DELTA = Fraction(1), Fraction(1)


def apart(places: list[Fraction]) -> Fraction:
    """The least distance of two bodies on a line."""
    return min(
        abs(a - b)
        for a, b in ((places[0], places[1]), (places[0], places[2]), (places[1], places[2]))
    )


def pull(places: list[Fraction], G: Fraction) -> list[Fraction]:
    """The acceleration of each body: minus G times the sum of m_j (x_i - x_j) / |x_i - x_j|^3."""
    return [
        sum(
            (
                -G * MASSES[j] * (places[i] - places[j]) / abs(places[i] - places[j]) ** 3
                for j in range(3)
                if j != i
            ),
            Fraction(0),
        )
        for i in range(3)
    ]


def g_and_its_rate(
    first: list[Fraction], second: list[Fraction], G: Fraction
) -> tuple[Fraction, Fraction]:
    """g and the rate of g, with the velocity of the difference w times the difference of places."""
    rho = [u - r for u, r in zip(second, first, strict=True)]
    nu = [W * x for x in rho]
    pulls = zip(pull(first, G), pull(second, G), strict=True)
    change = [b - a for a, b in pulls]
    g = Fraction(0)
    rate = Fraction(0)
    for m, x, y, z in zip(MASSES, rho, nu, change, strict=True):
        g += m * (W**2 * x**2 + y**2)
        rate += 2 * m * (W**2 * x * y + y * z)
    return g, rate


def gravity_for(L: Fraction, share: int) -> Fraction:
    """G with w^2 = L G M, or with w^2 = L G M / 2 for a share of 2."""
    return share * W**2 / (L * TOTAL)


def test_the_true_claim_holds_at_the_state() -> None:
    """This is about the claim, and does not read the program.

    With L = 2, delta = 1 and w^2 = L G M, and both motions apart by delta or more, the rate of g
    is at most 2 w g. It is 0.9237 of that."""
    L, G = Fraction(2), gravity_for(Fraction(2), 1)
    assert W**2 == L * G * TOTAL and L * DELTA**3 == 2
    assert apart(R) == Fraction(21, 20) and apart(U) == Fraction(53, 50)
    assert apart(R) >= DELTA and apart(U) >= DELTA
    g, rate = g_and_its_rate(R, U, G)
    assert g == Fraction(1, 10000)
    assert rate <= 2 * W * g


# Each version: its words, L, how much larger G is than w^2 = L G M says, the second motion, and
# the rate that it claims for g, in units of w g.
VERSIONS = [
    ("E' = w E", Fraction(2), 1, U, 1),
    ("w^2 = L G M / 2", Fraction(2), 2, U, 2),
    ("L delta^3 = 1", Fraction(1), 1, U, 2),
    ("no separation in the second motion", Fraction(2), 1, U_CLOSE, 2),
]


@pytest.mark.parametrize(("label", "L", "share", "second", "claimed"), VERSIONS)
def test_each_false_version_fails_at_an_exact_state(
    label: str, L: Fraction, share: int, second: list[Fraction], claimed: int
) -> None:
    """At the state all that the version assumes is true, and g rises faster than it claims.

    This is about the claim, and does not read the program. The refusals below tie it to the
    program: the first checker refuses the same four changes in the program itself.

    The version changes one thing from the true claim: w^2 is L G M, or half of it; L delta^3 is 2,
    or 1; both motions are delta apart, or only the first; E grows at 2 w E, or at w E."""
    G = gravity_for(L, share)
    assert (W**2 == L * G * TOTAL) is (share == 1), label
    assert (W**2 == L * G * TOTAL / 2) is (share == 2), label
    assert (1 if label.startswith("L delta^3") else 2) == (L * DELTA**3), label
    assert apart(R) >= DELTA, label
    assert (apart(second) >= DELTA) is (second is U), label
    g, rate = g_and_its_rate(R, second, G)
    assert rate > claimed * W * g, label


def test_the_exact_rates_of_the_four_states() -> None:
    """The rate of g against the claimed one: 0.9237 for the true claim, 1.8474, 1.3474, 1.3474 and
    13.47 for the four versions. Here each is only compared with 1, and with the other, exactly."""
    L = Fraction(2)
    g, rate = g_and_its_rate(R, U, gravity_for(L, 1))
    assert rate < 2 * W * g
    assert rate > W * g
    twice = g_and_its_rate(R, U, gravity_for(L, 2))
    assert twice[1] > 2 * W * twice[0]
    assert g_and_its_rate(R, U, gravity_for(Fraction(1), 1)) == twice
    g_close, rate_close = g_and_its_rate(R, U_CLOSE, gravity_for(L, 1))
    assert g_close == Fraction(361, 200)
    assert rate_close > 13 * 2 * W * g_close


# ---- The first checker refuses each false version, on the small part that uses the constant ----

SOURCE = PROGRAM.read_text(encoding="utf-8")
MARKS = [
    "the rate of g at one moment",
    "vectors",
    "the pull between two bodies is Lipschitz",
    "three bodies",
    "the motion of any pulls",
]


def _sections() -> list[str]:
    """The program cut at its `# ---- ` lines, each of which has to be there exactly once."""
    pieces = re.split(r"(?m)^(?=# ---- )", SOURCE)
    heads = [piece.splitlines()[0].removeprefix("# ---- ").lower() for piece in pieces[1:]]
    for number, mark in enumerate(MARKS):
        found = [head for head in heads if head.startswith(mark.lower())]
        assert len(found) == 1, f"section {mark!r} is not there exactly once: {heads}"
        assert pieces[1 + number].lower().startswith(f"# ---- {mark.lower()}"), (
            f"section {mark!r} is not in the place {number + 1}: {heads}"
        )
    return pieces


BEFORE, NUMBERS, VECTORS, PAIR, _THREE, MOTION = _sections()[:6]


def between(text: str, start: str, end: str) -> str:
    """The part of a text from `start` up to `end`, each of which has to be there exactly once."""
    assert text.count(start) == 1, f"{start!r} is not in the program exactly once"
    assert text.count(end) == 1, f"{end!r} is not in the program exactly once"
    return text[text.index(start) : text.index(end)]


def before(text: str, end: str) -> str:
    """The part of a text up to `end`, which has to be there exactly once."""
    assert text.count(end) == 1, f"{end!r} is not in the program exactly once"
    return text[: text.index(end)]


def refused(program: str) -> str | None:
    """Why the first checker refuses a program, or `None` if it accepts it."""
    result = check(program, "variant.totum.py")
    return None if result.ok else result.problems[0].message


def swapped(text: str, old: str, new: str) -> str:
    """The text with one place changed, which has to be there."""
    assert text.count(old) == 1, old
    return text.replace(old, new)


def test_the_true_parts_are_accepted() -> None:
    gap = between(MOTION, "@theorem\ndef the_gap_stays", "EXAMPLE_ANY = ")
    declared = (
        'A0, E, T, t = unknown("A", above=0), unknown("E"), unknown("T", above=0), unknown("t")\n'
    )
    declared += 'gap, gap_rate = unknown("gap"), unknown("gap_rate")\n'
    assert refused(BEFORE + NUMBERS + declared + gap) is None
    assert refused(BEFORE + NUMBERS + VECTORS + before(PAIR, "@theorem\ndef a_dot")) is None


def test_e_growing_at_w_e_is_refused() -> None:
    """The bound A E has to grow as fast as g can: at 2 w E, and not at w E."""
    gap = between(MOTION, "@theorem\ndef the_gap_stays", "EXAMPLE_ANY = ")
    declared = (
        'A0, E, T, t = unknown("A", above=0), unknown("E"), unknown("T", above=0), unknown("t")\n'
    )
    declared += 'gap, gap_rate = unknown("gap"), unknown("gap_rate")\n'
    why = refused(BEFORE + NUMBERS + declared + swapped(gap, "(E, 2 * w * E)", "(E, w * E)"))
    assert why is not None
    assert "cannot show that 'A E - gap > 0' lasts" in why


def test_a_gravity_constant_twice_as_large_is_refused() -> None:
    """With w^2 = L G M / 2 the scalar step is false, and so is the claimed rate."""
    other = swapped(NUMBERS, "w**2 == L * G * M,", "2 * w**2 == L * G * M,")
    other = swapped(other, "EX = (\n    [w == 1, L == 1,", "EX = (\n    [w == 1, L == 2,")
    why = refused(BEFORE + other)
    assert why is not None and "for every case" in why
    assert "2 w^2 N - 2 w^3 X + 2 w^4 R >= 0" in why


def test_l_delta_cubed_of_1_is_refused() -> None:
    """The inverse of a length at least delta is at most 1 / delta^3. With L delta^3 = 1 that is L,
    and not L / 2, so the pull is not as small as the claim says."""
    small = between(PAIR, "@theorem\ndef a_product", "@theorem\ndef a_dot")
    start = before(PAIR, "@theorem\ndef a_product")
    true = BEFORE + NUMBERS + VECTORS + start
    assert refused(true + small) is None
    why = refused(true + swapped(small, "L * delta**3 == 2", "L * delta**3 == 1"))
    assert why is not None and "'L - 2 inverse >= 0' does not hold in every case" in why


BOTH_APART = (
    "        a >= delta,\n        b >= delta,\n        kd > 0,\n        ke > 0,\n"
    "        L * delta**3 == 2,\n        kd * a**3"
)


def test_a_second_motion_that_is_not_kept_apart_is_refused() -> None:
    """The lemma that bounds the pull needs both lengths at least delta. Without b >= delta it
    cannot use the product of three lengths that it needs."""
    names = before(PAIR, "dv, ev = vec3")
    cut = swapped(
        names,
        BOTH_APART,
        BOTH_APART.replace("        b >= delta,\n", ""),
    )
    why = refused(BEFORE + NUMBERS + VECTORS + cut)
    assert why is not None and "delta + b >= 0" in why


def test_the_docstring_gives_the_growth_of_the_error_over_a_long_time() -> None:
    """The error is multiplied by e^(w T): 2.7 at w T = 1, 148 at 5 and 22026 at 10."""
    assert [round(math.exp(n), 1) for n in (1,)] == [2.7]
    assert [round(math.exp(n)) for n in (5, 10)] == [148, 22026]
    docstring = SOURCE.split('"""')[1]
    for number in ("2.7", "148", "22026"):
        assert number in docstring, number
