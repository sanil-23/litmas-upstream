"""The squared distance of two runs of three bodies grows at most like e^(2 w t), for a short time.

What it is for. Start the same three bodies twice, from starts that differ a little, and let both
run. How far apart can they get? This program proves a bound with no simulation. It holds for every
start, but only for two motions that keep every pair of bodies at least delta apart, up to a time
T. It is a first step to showing that a small error in a start stays small.

The claim. Take two motions of three bodies in space under Newton's gravity. Both have the masses
m1, m2, m3 above 0, with M = m1 + m2 + m3, and a gravity constant G above 0. Let g measure how far
apart they are: g is the sum over the bodies of m (w^2 |u - r|^2 + |q - v|^2), where r and u are
the places of a body in the two motions, and v and q are its velocities. Let delta and T be above 0.
Let L be the Lipschitz bound of the pull between two bodies that are at least delta apart:
L delta^3 = 2. Let w be the growth rate, with w^2 = L G M. Suppose that at every moment from 0 to
T every pair of bodies is at least delta apart in both motions. If g < A at first, then g < A E from
then on, where E = 1 at first and E grows at the rate 2 w E. So E is e^(2 w t), and
g < A e^(2 w T) for every t up to T.

Where it stops.
- The separation is assumed at every moment, in both motions. It is not proved. Nothing is said once
  a pair is closer than delta in either motion, or after T. That the second motion keeps its
  separation by itself, from a start near enough, is not shown here.
- It is a bound for short times. g is a square, so the size of the error grows by e^(w T) in all.
  That is 2.7 at w T = 1, 148 at 5, and 22026 at 10. Over a long time it says nothing useful.
- The step from E to e^(2 w T) is in separate theorems, `growth_factor_is_e_to_2_w_t` and
  `so_e_is_at_most_e_to_2_w_T`. The reader puts them together with the headline.
- All quantities are plain numbers. Nothing checks units.
- The second checker does not check that all the assumptions can hold together. Here they can. The
  `example` of the headline is a state: three bodies of mass 1/3 at the corners of a 3-4-5
  triangle, the second motion the same triangle moved by 1/10, at rest, with delta = 1, L = 2,
  G = 2, w = 2. And there are real motions that keep their separation for ever: in Lagrange's
  triangle of three bodies the sides never change, so delta may be a side, for every T.
- Nothing here is a law of nature. Newton's gravity is only the formula of the rates. There is no
  `@law`, and no `sorry`.

How it is built. The headline is
`two_motions_of_three_bodies_under_gravity_drift_apart_at_most_like_e`. Each pair of each motion
has a length l and an inverse cube k, two names that stand for the distance and for
1 / distance^3. They are tied to the places at every moment by l^2 = |x - x'|^2 and k l^3 = 1,
which keeps division and roots out of the motion. The steps are, in order: the pull between two
bodies is Lipschitz (`the_pull_difference_is_at_most_l_times_the_gap`); the rate of g is at most
2 w g (`the_rate_of_g_is_at_most_2_w_g`); that rate bound for the gravity of both motions; and the
growth of the bound (`the_gap_stays_below_a_times_e`). The theorem
`whatever_the_pulls_two_motions_drift_apart_at_most_like_e` is the same argument for any pulls D
whose squared size is at most L^2 times the squared gap, and is useful by itself.
"""

p, q, x, y = unknown("p"), unknown("q"), unknown("x"), unknown("y")


@theorem
def not_negative_times_not_negative():
    """Two numbers not below zero have a product not below zero."""
    with given(p >= 0, q >= 0):
        return show(p * q >= 0)


@theorem
def divide_out():
    """A number p above zero, with p y not below zero: y is not below zero."""
    with given(p > 0, p * y >= 0):
        return show(y >= 0)


@theorem
def equal_numbers_have_equal_squares():
    """If x = y then x^2 = y^2."""
    with given(x == y):
        return show(x**2 == y**2)


# ---- The rate of g at one moment: numbers only ----
w, L, G, M = (unknown(n, above=0) for n in ["w", "L", "G", "M"])
delta = unknown("delta", above=0)
Aa = [unknown(f"A{k}") for k in "123"]
Bb = [unknown(f"B{k}") for k in "123"]
Cc = [unknown(f"C{k}") for k in "123"]
Qq = [unknown(f"Q{k}", above=0) for k in "123"]
R, N, X = unknown("R"), unknown("N"), unknown("X")


def _a_fact(k):
    """-2 w C <= L (B + w^2 A)."""
    return L * (Bb[k] + w**2 * Aa[k]) + 2 * w * Cc[k] >= 0


def sums(unk):
    return Qq[0] * unk[0] + Qq[1] * unk[1] + Qq[2] * unk[2]


EX = (
    [w == 1, L == 1, G == 1, M == 1, R == 0, N == 0, X == 0]
    + [v == 0 for v in Aa + Bb + Cc]
    + [v == 1 for v in Qq]
)


@theorem
def the_rate_is_at_most_2_w_g():
    """On named scalars: 2 w^2 X - 2 G sum Q C <= 2 w (w^2 R + N), if w^2 = L G M and a, b, c hold.

    X is sum m rho.nu, R is sum m |rho|^2, N is sum m |nu|^2, C is nu_pair.D_pair,
    A is |rho_pair|^2, B is |nu_pair|^2 and Q is the product of the two masses of a pair.
    The facts: (a) -2 w C <= L (B + w^2 A) for each pair; (b) sum Q A <= M R and
    sum Q B <= M N; (c) 2 w X <= w^2 R + N.
    """
    with given(
        w**2 == L * G * M,
        *(_a_fact(k) for k in range(3)),
        sums(Aa) <= M * R,
        sums(Bb) <= M * N,
        2 * w * X <= w**2 * R + N,
        example=EX,
    ):
        slack = 2 * w * (w**2 * R + N) - 2 * w**2 * X + 2 * G * sums(Cc)
        assert show(
            w * slack >= 0,
            using=[
                not_negative_times_not_negative.where([(p, w**2), (q, w**2 * R + N - 2 * w * X)]),
                *(
                    not_negative_times_not_negative.where(
                        [(p, G * Qq[k]), (q, L * (Bb[k] + w**2 * Aa[k]) + 2 * w * Cc[k])]
                    )
                    for k in range(3)
                ),
                not_negative_times_not_negative.where([(p, G * L), (q, M * N - sums(Bb))]),
                not_negative_times_not_negative.where([(p, G * L * w**2), (q, M * R - sums(Aa))]),
            ],
        )
        return show(slack >= 0, using=[divide_out.where([(p, w), (y, slack)])])


# ---- vectors ----
def vec3(name):
    """A vector of three unknowns."""
    return vector(*(unknown(f"{name}{c}") for c in "xyz"))


s_rho, s_nu, s_D = vec3("rho"), vec3("nu"), vec3("D")


@theorem
def one_pair_pull_is_bounded():
    """With |D|^2 <= L^2 |rho|^2: L (|nu|^2 + w^2 |rho|^2) + 2 w nu.D is not below zero."""
    with given(norm_squared(s_D) <= L**2 * norm_squared(s_rho)):
        claim = L * (norm_squared(s_nu) + w**2 * norm_squared(s_rho)) + 2 * w * dot(s_nu, s_D)
        assert show(L * claim >= 0, using=[norm_squared(s_nu * L + s_D * w) >= 0])
        return show(claim >= 0, using=[divide_out.where([(p, L), (y, claim)])])


x1, x2, x3 = vec3("x1"), vec3("x2"), vec3("x3")
n1, n2, n3 = (unknown(f"n{k}", above=0) for k in "123")


@theorem
def lagrange_inequality():
    """The sum over pairs of n n' |x - x'|^2 is at most (n1 + n2 + n3) times the sum of n |x|^2."""
    tot = x1 * n1 + x2 * n2 + x3 * n3
    return show(
        n1 * n2 * norm_squared(x1 - x2)
        + n1 * n3 * norm_squared(x1 - x3)
        + n2 * n3 * norm_squared(x2 - x3)
        <= (n1 + n2 + n3) * (n1 * norm_squared(x1) + n2 * norm_squared(x2) + n3 * norm_squared(x3)),
        using=[norm_squared(tot) >= 0],
    )


# ---- the pull between two bodies is Lipschitz ----
a, b, s = unknown("a"), unknown("b"), unknown("s")
kd, ke = unknown("kd"), unknown("ke")
ua, ub, uc = unknown("ua", above=0), unknown("ub", above=0), unknown("uc", above=0)
inverse, product = unknown("inverse", above=0), unknown("product", above=0)
nd, ne = unknown("nd"), unknown("ne")


@theorem
def a_product_of_lengths_is_at_least_the_cube():
    """With ua, ub, uc at least delta above 0: ua ub uc >= delta^3."""
    with given(ua >= delta, ub >= delta, uc >= delta):
        return show(
            ua * ub * uc >= delta**3,
            using=[
                not_negative_times_not_negative.where([(p, ua - delta), (q, ub * uc)]),
                not_negative_times_not_negative.where([(p, ub - delta), (q, uc * delta)]),
                not_negative_times_not_negative.where([(p, uc - delta), (q, delta**2)]),
            ],
        )


@theorem
def an_inverse_of_a_large_product_is_small():
    """With inverse, product, delta and L above 0, inverse * product = 1, product >= delta^3 and
    L delta^3 = 2: 2 inverse <= L."""
    with given(inverse * product == 1, product >= delta**3, L * delta**3 == 2):
        return show(
            2 * inverse <= L,
            using=[
                not_negative_times_not_negative.where([(p, L * inverse), (q, product - delta**3)])
            ],
        )


@theorem
def a_dot_is_below_the_product_of_lengths():
    """From s^2 <= ua^2 ub^2 with ua, ub above 0: s <= ua ub."""
    with given(s**2 <= ua**2 * ub**2):
        return show(s <= ua * ub)


@theorem
def the_pull_bound_from_its_two_steps():
    """With a, b, kd, ke above 0, kd a^3 = 1, ke b^3 = 1, kd ke a b (a + b) <= L, kd ke <= L^2
    and s <= a b: kd^2 a^2 + ke^2 b^2 - 2 kd ke s <= L^2 (a^2 + b^2 - 2 s)."""
    with given(
        a > 0,
        b > 0,
        kd > 0,
        ke > 0,
        kd * a**3 == 1,
        ke * b**3 == 1,
        kd * ke * a * b * (a + b) <= L,
        kd * ke <= L**2,
        s <= a * b,
        example=[a == 1, b == 1, kd == 1, ke == 1, L == 2, s == 1],
    ):
        both = kd * ke * a * b * (a + b)
        return show(
            kd**2 * a**2 + ke**2 * b**2 - 2 * kd * ke * s <= L**2 * (a**2 + b**2 - 2 * s),
            using=[
                not_negative_times_not_negative.where([(p, (a - b) ** 2), (q, L - both)]),
                not_negative_times_not_negative.where(
                    [(p, (a - b) ** 2 * (L - both)), (q, L + both)]
                ),
                not_negative_times_not_negative.where([(p, a * b - s), (q, L**2 - kd * ke)]),
                equal_numbers_have_equal_squares.where([(x, kd * a - ke * b), (y, both * (b - a))]),
            ],
        )


@theorem
def the_pull_difference_in_names():
    """With a, b >= delta, kd, ke above 0, L delta^3 = 2, kd a^3 = 1, ke b^3 = 1, nd = a^2,
    ne = b^2 and s^2 <= nd ne: kd^2 nd + ke^2 ne - 2 kd ke s <= L^2 (ne + nd - 2 s)."""
    with given(
        a >= delta,
        b >= delta,
        kd > 0,
        ke > 0,
        L * delta**3 == 2,
        kd * a**3 == 1,
        ke * b**3 == 1,
        nd == a**2,
        ne == b**2,
        s**2 <= nd * ne,
        example=[a == 1, b == 1, delta == 1, kd == 1, ke == 1, L == 2, nd == 1, ne == 1, s == 1],
    ):
        return show(
            kd**2 * nd + ke**2 * ne - 2 * kd * ke * s <= L**2 * (ne + nd - 2 * s),
            using=[
                a_dot_is_below_the_product_of_lengths.where([(ua, a), (ub, b)]),
                a_product_of_lengths_is_at_least_the_cube.where([(ua, a), (ub, a), (uc, a)]),
                an_inverse_of_a_large_product_is_small.where([(inverse, kd), (product, a**3)]),
                a_product_of_lengths_is_at_least_the_cube.where([(ua, b), (ub, b), (uc, b)]),
                an_inverse_of_a_large_product_is_small.where([(inverse, ke), (product, b**3)]),
                a_product_of_lengths_is_at_least_the_cube.where([(ua, a), (ub, b), (uc, b)]),
                an_inverse_of_a_large_product_is_small.where(
                    [(inverse, kd * ke * a**2 * b), (product, a * b**2)]
                ),
                a_product_of_lengths_is_at_least_the_cube.where([(ua, a), (ub, a), (uc, b)]),
                an_inverse_of_a_large_product_is_small.where(
                    [(inverse, kd * ke * a * b**2), (product, a**2 * b)]
                ),
                not_negative_times_not_negative.where([(p, L), (q, L - 2 * kd)]),
                not_negative_times_not_negative.where([(p, kd), (q, L - 2 * ke)]),
                not_negative_times_not_negative.where([(p, kd), (q, ke)]),
                the_pull_bound_from_its_two_steps,
            ],
        )


dv, ev = vec3("d"), vec3("e")


@theorem
def cauchy_squared():
    """(d.e)^2 <= |d|^2 |e|^2."""
    return show(
        dot(dv, ev) ** 2 <= norm_squared(dv) * norm_squared(ev),
        using=[norm_squared(cross(dv, ev)) >= 0],
    )


PAIR_EXAMPLE = [
    a == 1,
    b == 1,
    delta == 1,
    L == 2,
    kd == 1,
    ke == 1,
    dv[0] == 1,
    dv[1] == 0,
    dv[2] == 0,
    ev[0] == 1,
    ev[1] == 0,
    ev[2] == 0,
]


@theorem
def the_pull_difference_is_at_most_l_times_the_gap():
    """If |d| and |e| are at least delta, kd |d|^3 = 1, ke |e|^3 = 1 and L delta^3 = 2, then
    |ke e - kd d|^2 <= L^2 |e - d|^2. (`a` and `b` are the lengths |d| and |e|.)"""
    with given(
        a >= delta,
        b >= delta,
        kd > 0,
        ke > 0,
        L * delta**3 == 2,
        a**2 == norm_squared(dv),
        b**2 == norm_squared(ev),
        kd * a**3 == 1,
        ke * b**3 == 1,
        example=PAIR_EXAMPLE,
    ):
        return show(
            norm_squared(ev * ke - dv * kd) <= L**2 * norm_squared(ev - dv),
            using=[
                cauchy_squared,
                the_pull_difference_in_names.where(
                    [(nd, norm_squared(dv)), (ne, norm_squared(ev)), (s, dot(dv, ev))]
                ),
            ],
        )


# ---- three bodies: what g, its rate and the facts are, for any vectors ----
ms = [unknown(f"m{n}", above=0) for n in "123"]
mass = ms[0] + ms[1] + ms[2]
pairs = [(0, 1), (0, 2), (1, 2)]


def add_all(parts):
    """The sum of a list of formulas or vectors."""
    out = parts[0]
    for part in parts[1:]:
        out = out + part
    return out


def swap(names, vecs):
    """Pairs for `where`: each coordinate unknown of `names` for the formula of `vecs`."""
    return [(names[c], vecs[c]) for c in range(3)]


def parts_of(rhos, nus, Ds):
    """g, the closed form of its rate, and the scalars of the rate inequality, for any vectors."""
    gaps = [rhos[i] - rhos[j] for (i, j) in pairs]
    speeds = [nus[i] - nus[j] for (i, j) in pairs]
    out = {
        "gaps": gaps,
        "speeds": speeds,
        "R": add_all([ms[i] * norm_squared(rhos[i]) for i in range(3)]),
        "N": add_all([ms[i] * norm_squared(nus[i]) for i in range(3)]),
        "X": add_all([ms[i] * dot(rhos[i], nus[i]) for i in range(3)]),
        "A": [norm_squared(g_) for g_ in gaps],
        "B": [norm_squared(s_) for s_ in speeds],
        "C": [dot(speeds[k], Ds[pairs[k]]) for k in range(3)],
        "Q": [ms[i] * ms[j] for (i, j) in pairs],
    }
    out["size"] = w**2 * out["R"] + out["N"]
    out["rate"] = 2 * w**2 * out["X"] - 2 * G * add_all(
        [out["Q"][k] * out["C"][k] for k in range(3)]
    )
    return out


def lipschitz_of(Ds, gaps):
    """For each pair, the squared pull difference is at most L^2 times the squared gap."""
    return [norm_squared(Ds[pr]) <= L**2 * gaps[k] for k, pr in enumerate(pairs)]


def lag(vecs):
    """The `where` pairs that put three vectors in the lemma of Lagrange."""
    return (
        swap(x1, vecs[0])
        + swap(x2, vecs[1])
        + swap(x3, vecs[2])
        + [(n1, ms[0]), (n2, ms[1]), (n3, ms[2])]
    )


def the_squares():
    """2 w X <= w^2 R + N, from the squares of w rho - nu."""
    return [norm_squared(rhos[i] * w - nus[i]) >= 0 for i in range(3)]


rhos = [vec3(f"rho{n}") for n in "123"]
nus = [vec3(f"nu{n}") for n in "123"]
Ds = {pr: vec3(f"D{pr[0] + 1}{pr[1] + 1}") for pr in pairs}
abstract = parts_of(rhos, nus, Ds)
size = abstract["size"]


def _acceleration(i):
    """How fast nu_i changes, for the pull differences D (D_ji = - D_ij)."""
    return add_all(
        [(Ds[(i, j)] if i < j else -Ds[(j, i)]) * (-G * ms[j]) for j in range(3) if j != i]
    )


rates = [(rhos[i][c], nus[i][c]) for i in range(3) for c in range(3)] + [
    (nus[i][c], _acceleration(i)[c]) for i in range(3) for c in range(3)
]


@theorem
def the_squares_of_w_rho_minus_nu():
    """2 w X <= w^2 R + N, where X = sum m rho.nu, R = sum m |rho|^2 and N = sum m |nu|^2."""
    return show(
        2 * abstract["X"] * w <= w**2 * abstract["R"] + abstract["N"],
        using=the_squares(),
    )


def scalar_facts():
    """The facts that the rate inequality of scalars needs, as `using`, for the abstract vectors."""
    facts = [
        one_pair_pull_is_bounded.where(
            swap(s_rho, abstract["gaps"][k])
            + swap(s_nu, abstract["speeds"][k])
            + swap(s_D, Ds[pairs[k]])
        )
        for k in range(3)
    ]
    facts += [lagrange_inequality.where(lag(rhos)), lagrange_inequality.where(lag(nus))]
    return [*facts, the_squares_of_w_rho_minus_nu]


def scalar_where():
    """The scalar theorem for the scalars of the abstract vectors."""
    return the_rate_is_at_most_2_w_g.where(
        [(M, mass), (R, abstract["R"]), (N, abstract["N"]), (X, abstract["X"])]
        + [(Aa[k], abstract["A"][k]) for k in range(3)]
        + [(Bb[k], abstract["B"][k]) for k in range(3)]
        + [(Cc[k], abstract["C"][k]) for k in range(3)]
        + [(Qq[k], abstract["Q"][k]) for k in range(3)]
    )


# ---- the motion of any pulls, and the headline for them ----
A0, E, T, t = unknown("A", above=0), unknown("E"), unknown("T", above=0), unknown("t")
gap, gap_rate = unknown("gap"), unknown("gap_rate")


@theorem
def the_rate_of_g_is_at_most_2_w_g():
    """At each moment g' <= 2 w g, if w^2 = L G M and each |D|^2 <= L^2 |rho_pair|^2.

    Here nu_i' = - G sum_j m_j D_ij, with D_ij the difference of the pulls on i and j."""
    with given(w**2 == L * G * mass, *lipschitz_of(Ds, abstract["A"])):
        return show(change(size, rates) <= 2 * w * size, using=[*scalar_facts(), scalar_where()])


@theorem
def the_gap_stays_below_a_times_e():
    """If g changes at most at 2 w g at every moment, and A E - g is above 0 at first, it stays
    above 0 while 0 <= t <= T. Here E changes at the rate 2 w E."""
    return lasts(
        [(gap, gap_rate), (E, 2 * w * E), (t, 1)],
        always=[A0 * E - gap > 0],
        throughout=[gap_rate <= 2 * w * gap, t >= 0, t <= T],
        example=[w == 1, A0 == 1, E == 1, t == 0, T == 1, gap == 0, gap_rate == 0],
    )


EXAMPLE_ANY = (
    [w == 1, L == 1, G == 1, T == 1, A0 == 1, E == 1, t == 0]
    + [m == exact("1/3") for m in ms]
    + [v == 0 for r_ in rhos + nus + list(Ds.values()) for v in [r_[0], r_[1], r_[2]]]
)


@theorem
def whatever_the_pulls_two_motions_drift_apart_at_most_like_e():
    """For ANY pulls with |D|^2 <= L^2 |rho|^2 for each pair, w^2 = L G M, and 0 <= t <= T: g < A E.

    Here g < A at first, and A, T and w are above 0. The pull differences D (nine numbers) may
    change freely. E changes at the rate 2 w E and is 1
    at the start, so E is e^(2 w t). It holds as long as the bound on D holds at every moment, and
    for 0 <= t <= T, and no longer.
    """
    with given(w**2 == L * G * mass):
        return joined(
            [
                the_rate_of_g_is_at_most_2_w_g,
                the_gap_stays_below_a_times_e.where([(gap, size), (gap_rate, change(size, rates))]),
            ],
            [*rates, (E, 2 * w * E), (t, 1)],
            always=[A0 * E - size > 0],
            start=[size < A0, E == 1, t == 0],
            throughout=[*lipschitz_of(Ds, abstract["A"]), t >= 0, t <= T],
            example=EXAMPLE_ANY,
        )


# ---- E is e^(2 w t), and so at most e^(2 w T) ----
@theorem
def the_factor_starts_at_one():
    """With E = 1 and t = 0, E e^(-2 w t) is 1."""
    with given(E == 1, t == 0):
        return show(E * exp(-2 * w * t) <= 1) and show(E * exp(-2 * w * t) >= 1)


@theorem
def growth_factor_is_e_to_2_w_t():
    """E grows at the rate 2 w E, so E e^(-2 w t) keeps its value: 1 if E starts at 1."""
    return lasts(
        [(E, 2 * w * E), (t, 1)],
        always=[],
        never_falls=[E * exp(-2 * w * t) <= 1, E * exp(-2 * w * t) >= 1],
        throughout=[t >= 0],
        example=[E == 1, t == 0, w == 1],
    )


@theorem
def so_e_is_at_most_e_to_2_w_T():
    """From E e^(-2 w t) <= 1 and t <= T, with w above 0: E <= e^(2 w T)."""
    with given(E * exp(-2 * w * t) <= 1, t <= T):
        after = show(exp(2 * w * t) <= exp(2 * w * T))
        unity = show(exp(-2 * w * t) * exp(2 * w * t) == 1)
        return show(
            exp(2 * w * T) >= E,
            using=[
                not_negative_times_not_negative.where(
                    [(p, exp(2 * w * t)), (q, 1 - E * exp(-2 * w * t))]
                ),
                unity,
                after,
            ],
        )


# ---- Newton's gravity, two motions written out: 36 moving unknowns, the clock t and E ----
# No division and no root enters the motion. Each pair of each motion has two names: a length l and
# an inverse cube k. The claims l^2 = |x_i - x_j|^2, k l^3 = 1 and l >= delta hold at every moment
# (they are `throughout`). They define l = |x_i - x_j| and k = 1 / |x_i - x_j|^3, and
# `l >= delta` is the separation. (`k > 0` follows from the others, and is kept.) The names have
# no `above=`, as an unknown with no rate and a bound counts as fixed, and l and k have to move.
rs = [vec3(f"r{n}") for n in "123"]  # places of the first motion
vs = [vec3(f"v{n}") for n in "123"]  # its velocities
us = [vec3(f"u{n}") for n in "123"]  # places of the second motion
qs = [vec3(f"q{n}") for n in "123"]  # its velocities
lr = {pr: unknown(f"lr{pr[0] + 1}{pr[1] + 1}") for pr in pairs}
kr = {pr: unknown(f"kr{pr[0] + 1}{pr[1] + 1}") for pr in pairs}
lu = {pr: unknown(f"lu{pr[0] + 1}{pr[1] + 1}") for pr in pairs}
ku = {pr: unknown(f"ku{pr[0] + 1}{pr[1] + 1}") for pr in pairs}


def _key(i, j):
    return (min(i, j), max(i, j))


def definitions(places, lens, inverse_cubes):
    """For each pair: l^2 = |x - x'|^2, k l^3 = 1, and l >= delta."""
    claims = []
    for i, j in pairs:
        l_, k_ = lens[(i, j)], inverse_cubes[(i, j)]
        claims += [
            l_**2 == norm_squared(places[i] - places[j]),
            k_ * l_**3 == 1,
            l_ >= delta,
            k_ > 0,
        ]
    return claims


apart_and_defined = definitions(rs, lr, kr) + definitions(us, lu, ku)


def _pulled_by_gravity(places, cubes, i):
    """Acceleration of body i: minus G times the sum over j of m_j k_ij (x_i - x_j)."""
    return add_all(
        [(places[i] - places[j]) * (-G * ms[j] * cubes[_key(i, j)]) for j in range(3) if j != i]
    )


gravity_rates = (
    [(rs[i][c], vs[i][c]) for i in range(3) for c in range(3)]
    + [(us[i][c], qs[i][c]) for i in range(3) for c in range(3)]
    + [(vs[i][c], _pulled_by_gravity(rs, kr, i)[c]) for i in range(3) for c in range(3)]
    + [(qs[i][c], _pulled_by_gravity(us, ku, i)[c]) for i in range(3) for c in range(3)]
)
rhos_g = [us[i] - rs[i] for i in range(3)]
nus_g = [qs[i] - vs[i] for i in range(3)]
Ds_g = {pr: (us[pr[0]] - us[pr[1]]) * ku[pr] - (rs[pr[0]] - rs[pr[1]]) * kr[pr] for pr in pairs}
real = parts_of(rhos_g, nus_g, Ds_g)
size_g = real["size"]
inside = [(rhos[i][c], rhos_g[i][c]) for i in range(3) for c in range(3)]
inside += [(nus[i][c], nus_g[i][c]) for i in range(3) for c in range(3)]
inside += [(Ds[pr][c], Ds_g[pr][c]) for pr in pairs for c in range(3)]

# A 3-4-5 triangle for the first motion, and the same moved by 1/10 for the second one.
_corners = [(0, 0, 0), (3, 0, 0), (0, 4, 0)]
_length = {(0, 1): 3, (0, 2): 4, (1, 2): 5}
EXAMPLE_GRAVITY = (
    [w == 2, L == 2, G == 2, delta == 1, T == 1, A0 == 1, E == 1, t == 0]
    + [m == exact("1/3") for m in ms]
    + [rs[i][c] == _corners[i][c] for i in range(3) for c in range(3)]
    + [
        us[i][c] == _corners[i][c] + (exact("1/10") if c == 0 else 0)
        for i in range(3)
        for c in range(3)
    ]
    + [v == 0 for vec in vs + qs for v in (vec[0], vec[1], vec[2])]
    + [lr[pr] == _length[pr] for pr in pairs]
    + [lu[pr] == _length[pr] for pr in pairs]
    + [kr[pr] == exact(f"1/{_length[pr] ** 3}") for pr in pairs]
    + [ku[pr] == exact(f"1/{_length[pr] ** 3}") for pr in pairs]
)


def gap_of_pair(pr):
    """The lemma of Lipschitz, for the pair pr of both motions."""
    d_, e_ = rs[pr[0]] - rs[pr[1]], us[pr[0]] - us[pr[1]]
    return the_pull_difference_is_at_most_l_times_the_gap.where(
        swap(dv, d_) + swap(ev, e_) + [(a, lr[pr]), (b, lu[pr]), (kd, kr[pr]), (ke, ku[pr])]
    )


@theorem
def gravity_pulls_two_motions_apart_at_most_at_the_rate_2_w_g():
    """At each moment g changes at most at 2 w g, for two motions under gravity, delta apart.

    The pull between two bodies is Lipschitz with the bound L when they are delta apart, so the
    three pull differences meet what `the_rate_of_g_is_at_most_2_w_g` asks.
    """
    with given(
        w**2 == L * G * mass, L * delta**3 == 2, *apart_and_defined, example=EXAMPLE_GRAVITY
    ):
        return show(
            change(size_g, gravity_rates) <= 2 * w * size_g,
            using=[
                *(gap_of_pair(pr) for pr in pairs),
                the_rate_of_g_is_at_most_2_w_g.where(inside),
            ],
        )


@theorem
def two_motions_of_three_bodies_under_gravity_drift_apart_at_most_like_e():
    """Two motions of three bodies under gravity keep g < A E, with every pair delta apart in both.

    Given: masses, G, delta, T and A above 0, L delta^3 = 2, and w^2 = L G M.
    At every moment, assumed and not proved: 0 <= t <= T, and for each pair of each motion a length
    l and an inverse cube k, with l^2 the squared distance, k l^3 = 1, k above 0, and l >= delta.
    At first: g < A, E = 1, t = 0. From then on: g < A E, where E grows at the rate 2 w E.
    So g < A e^(2 w t), and at most A e^(2 w T); the last step is `so_e_is_at_most_e_to_2_w_T`.
    It says nothing where a pair is closer than delta in either motion, or after T.
    """
    with given(w**2 == L * G * mass, L * delta**3 == 2, example=EXAMPLE_GRAVITY):
        return joined(
            [
                gravity_pulls_two_motions_apart_at_most_at_the_rate_2_w_g,
                the_gap_stays_below_a_times_e.where(
                    [(gap, size_g), (gap_rate, change(size_g, gravity_rates))]
                ),
            ],
            [*gravity_rates, (E, 2 * w * E), (t, 1)],
            always=[A0 * E - size_g > 0],
            start=[size_g < A0, E == 1, t == 0],
            throughout=[*apart_and_defined, t >= 0, t <= T],
            example=EXAMPLE_GRAVITY,
        )
