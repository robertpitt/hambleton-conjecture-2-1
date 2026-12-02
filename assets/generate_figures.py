"""Regenerate the static figures for the Hambleton visual walkthrough.

Requires Python 3.10+, matplotlib, and numpy. All arithmetic data use exact
Python integers; floating point is used only to place marks on the figures.
"""

from pathlib import Path
from math import comb, factorial, gcd, isqrt, prod, sqrt
import json

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import Circle, Patch, Polygon
import numpy as np


BASE = Path(__file__).resolve().parent
VECTOR = BASE / "vector"
VECTOR.mkdir(exist_ok=True)

INK = "#193342"
BLUE = "#176A82"
BLUE_LIGHT = "#DFEDF2"
RED = "#B83E38"
RED_LIGHT = "#F9E3DF"
GOLD = "#AD7A25"
GOLD_LIGHT = "#F4E8CD"
GRAY = "#63727C"
GRID = "#DDE4E8"
PALE = "#F0F3F5"
WHITE = "#FFFFFF"

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 11,
    "axes.labelsize": 11,
    "axes.titlesize": 13,
    "axes.titleweight": "medium",
    "text.color": INK,
    "axes.labelcolor": INK,
    "xtick.color": GRAY,
    "ytick.color": GRAY,
    "axes.edgecolor": GRID,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.facecolor": WHITE,
    "figure.facecolor": WHITE,
    "savefig.facecolor": WHITE,
    "svg.fonttype": "none",
})


def beta(n, r):
    assert n > 0 and n % 2 == 1 and 2*r + 1 <= n
    m, s = (n-1)//2, r//2
    t = r-s
    return (-1)**s * comb(m-t, s) - (-2)**r * comb(m, r)


def vp(x, p):
    x = abs(x)
    assert x != 0
    result = 0
    while x % p == 0:
        x //= p
        result += 1
    return result


def quantities(n, p, r):
    s, t = r//2, r-r//2
    v_constants = list(range(1, 2*t, 2))
    u_constants = list(range(2*t+1, 2*r, 2))
    v0 = prod(v_constants)
    vn = prod(a-n for a in v_constants)
    un = prod(a-n for a in u_constants)
    b = beta(n, r)
    delta = v0-vn
    assert factorial(r)*b == un*delta
    return {
        "n": n, "p": p, "r": r,
        "V_constants": v_constants, "U_constants": u_constants,
        "V0": v0, "Vn": vn, "delta_V": delta, "U_n": un,
        "factorial_r": factorial(r), "beta": b,
        "alpha": b % n, "gcd": gcd(n, b),
        "p_counts": [vp(n, p), vp(delta, p), vp(un, p),
                     vp(factorial(r), p), vp(b, p)],
    }


def save(fig, stem):
    fig.savefig(BASE / f"{stem}.png", dpi=200)
    fig.savefig(VECTOR / f"{stem}.svg")
    plt.close(fig)


def parameter_space():
    fig, axes = plt.subplots(1, 2, figsize=(13, 6.7), sharex=True, sharey=True)
    fig.subplots_adjust(left=.075, right=.98, top=.79, bottom=.20, wspace=.17)
    fig.suptitle("Where the nonzero guarantee applies", fontsize=19, y=.975)
    fig.text(.5, .905, "Two slices through the same inequalities; labelled dots are exact integer cases.",
             ha="center", color=GRAY)
    handles = [
        Patch(facecolor=BLUE_LIGHT, label="Proved local range"),
        Patch(facecolor=GOLD_LIGHT, label="Original conjecture"),
        Line2D([], [], marker="o", linestyle="none", color=BLUE,
               label="Nonzero remainder"),
        Line2D([], [], marker="x", linestyle="none", color=RED,
               markeredgewidth=2, label="Zero remainder"),
    ]
    fig.legend(handles=handles, ncol=4, loc="upper center",
               bbox_to_anchor=(.5, .889), frameon=False, fontsize=10)

    for ax, n, p, indices in [
        (axes[0], 91, 7, [9, 10, 11]),
        (axes[1], 27, 3, [4, 5]),
    ]:
        xmin, xmax, ymin, ymax = .7, 2.02, .82, 2.0
        boundary = (3*p+1)/(2*p)
        xx = np.linspace(1, boundary, 160)
        lower = np.sqrt(2*p*xx+1)/p
        ax.fill_between(xx, np.maximum(ymin, lower), ymax,
                        color=BLUE_LIGHT, zorder=0)
        ax.plot([1, 1], [max(ymin, sqrt(2*p+1)/p), ymax],
                color=BLUE, lw=1)
        ax.plot([boundary, boundary], [max(ymin, sqrt(2*p*boundary+1)/p), ymax],
                color=BLUE, lw=1, ls=(0, (4, 3)))
        triangle = Polygon([(1, 1), (1, 1.5), (1.5, 1.5)],
                           closed=True, facecolor=GOLD_LIGHT,
                           edgecolor=GOLD, lw=1.1, ls=(0, (4, 3)), zorder=1)
        ax.add_patch(triangle)
        xx_domain = np.linspace(xmin, xmax, 200)
        domain = np.sqrt(2*p*xx_domain+1)/p
        ax.fill_between(xx_domain, ymin, np.maximum(ymin, domain),
                        color=PALE, zorder=0)
        ax.plot(xx_domain, domain, color=GRAY, lw=.8, zorder=1)
        ax.plot([ymin, ymax], [ymin, ymax], color=GRAY, lw=.8,
                ls=(0, (2, 3)), zorder=1)
        ax.text(1.88, 1.91, r"$r=\sqrt{n}$", ha="right", color=GRAY,
                fontsize=10, rotation=35)
        yy = sqrt(n)/p
        rs = [r for r in range(2, min(2*p-1, (n-1)//2)+1)
              if xmin <= r/p <= xmax]
        ax.plot([r/p for r in rs], [yy]*len(rs), color=GRAY, lw=.65, zorder=2)
        ax.scatter([r/p for r in rs], [yy]*len(rs), s=16,
                   color=GRAY, alpha=.55, zorder=3)
        annotations = {
            (91, 9): (-43, 45, "r = 9\ninside both"),
            (91, 10): (-4, -61, "r = 10\nproved only"),
            (91, 11): (44, 48, "r = 11\nfirst excluded"),
            (27, 4): (-35, 40, "r = 4\nproved"),
            (27, 5): (24, -59, "r = 5\nfirst excluded"),
        }
        for r in indices:
            a = beta(n, r) % n
            ax.scatter([r/p], [yy], s=75 if a else 90,
                       marker="o" if a else "x", color=BLUE if a else RED,
                       linewidths=1.8, zorder=5)
            dx, dy, label = annotations[(n, r)]
            ax.annotate(label, xy=(r/p, yy), xytext=(dx, dy),
                        textcoords="offset points", ha="center", va="center",
                        fontsize=10, color=INK,
                        arrowprops={"arrowstyle": "-", "color": GRAY, "lw": .8},
                        bbox={"facecolor": WHITE, "edgecolor": "none", "alpha": .88, "pad": 2})
        ax.set_title(f"n = {n}, p = {p}", pad=12)
        ax.set_xlim(xmin, xmax)
        ax.set_ylim(ymin, ymax)
        ax.set_xticks([.75, 1, 1.25, 1.5, 1.75, 2])
        ax.set_yticks([1, 1.25, 1.5, 1.75, 2])
        ax.set_xlabel(r"Chosen index relative to the prime:  $x=r/p$", labelpad=10)
        ax.grid(axis="y", color=GRID, lw=.6, zorder=-1)
        ax.set_axisbelow(True)
    axes[0].set_ylabel(r"Size relative to the prime:  $y=\sqrt{n}/p$", labelpad=12)
    fig.text(.075, .055,
             "Shading represents inequality bounds, not a continuum of valid integers. "
             "The dashed right boundary is excluded.\n"
             "Grey below the curved boundary is outside the binomial domain. "
             "The n = 27 example is outside the original conjecture.",
             fontsize=10, color=GRAY)
    save(fig, "01_parameter_space")


def residue_landscape():
    fig, axes = plt.subplots(2, 1, figsize=(13, 8.4))
    fig.subplots_adjust(left=.075, right=.98, top=.84, bottom=.18, hspace=.55)
    fig.suptitle("The actual remainders", fontsize=19, y=.975)
    handles = [
        Line2D([], [], marker="o", linestyle="none", color=BLUE, label="Nonzero remainder"),
        Line2D([], [], marker="x", linestyle="none", color=RED,
               markeredgewidth=2, label="Zero remainder"),
        Patch(facecolor=BLUE_LIGHT, label="Guaranteed integer indices"),
    ]
    fig.legend(handles=handles, ncol=3, loc="upper center",
               bbox_to_anchor=(.5, .935), frameon=False)
    for ax, n, p, rmax in [(axes[0], 91, 7, 16), (axes[1], 27, 3, 8)]:
        rs = list(range(2, rmax+1))
        alphas = [beta(n, r) % n for r in rs]
        last = (3*p-1)//2
        ax.axvspan(p-.43, last+.43, color=BLUE_LIGHT, zorder=0)
        ax.axhline(0, color=GRAY, lw=.8)
        for r, a in zip(rs, alphas):
            if a:
                ax.vlines(r, 0, a, color=BLUE, lw=2, alpha=.55)
                ax.scatter(r, a, color=BLUE, s=42, zorder=3)
                ax.annotate(str(a), (r, a), xytext=(0, 7),
                            textcoords="offset points", ha="center", fontsize=10)
            else:
                ax.scatter(r, 0, marker="x", color=RED, s=53, lw=1.7, zorder=3)
                ax.annotate("0", (r, 0), xytext=(0, -16),
                            textcoords="offset points", ha="center", fontsize=9, color=RED)
        ax.set_title(f"n = {n}, p = {p}  ·  Guaranteed: r = {p} through {last}",
                     loc="left", pad=13)
        ax.set_xlim(1.4, rmax+.6)
        ax.set_ylim(-.09*n, 1.08*n)
        ax.set_xticks(rs)
        ax.set_xlabel("Integer index r", labelpad=9)
        ax.set_ylabel(r"Least nonnegative remainder $\alpha$", labelpad=10)
        ax.grid(axis="y", color=GRID, lw=.6)
        ax.set_axisbelow(True)
    fig.text(.075, .045,
             "Each value is calculated with exact integer arithmetic. Zero means n divides the binomial expression.\n"
             "Outside the shaded interval, either outcome is possible; n = 91 is nonzero again at r = 13.",
             fontsize=10, color=GRAY)
    save(fig, "02_residue_landscape")


def product_mechanism():
    fig, ax = plt.subplots(figsize=(13, 6.7))
    fig.subplots_adjust(left=.04, right=.98, top=.81, bottom=.17)
    fig.suptitle("The extra odd constant that changes the product", fontsize=19, y=.975)
    fig.text(.5, .90, "n = 91, p = 7  ·  Circles show constants a; the evaluated factors are a − 91.",
             ha="center", color=GRAY)
    states = [(10, 4.6, 3.5), (11, 1.8, .7)]
    for r, yv, yu in states:
        d = quantities(91, 7, r)
        ax.text(-2.3, yv+.58, f"r = {r}", fontsize=13, fontweight="medium")
        for label, constants, yy in [("V", d["V_constants"], yv), ("U", d["U_constants"], yu)]:
            ax.text(-.2, yy, label, ha="right", va="center", fontsize=12, fontweight="medium")
            for a in constants:
                special = a == 7 and label == "V"
                entered = a == 21 and label == "U"
                color = BLUE_LIGHT if special else RED_LIGHT if entered else PALE
                ax.scatter([a], [yy], s=650, c=[color], edgecolors="none", zorder=2)
                ax.text(a, yy, str(a), ha="center", va="center", fontsize=12, zorder=3)
                if special or entered:
                    ax.text(a, yy-.53, "p" if special else "3p",
                            ha="center", va="center", color=BLUE if special else RED, fontsize=10)
        count = d["p_counts"][2]
        ax.text(22.2, yu, f"U(n) contains\n{count} factor{'s' if count != 1 else ''} of 7",
                ha="left", va="center", fontsize=11, color=BLUE if count == 0 else RED)
    ax.annotate("", xy=(11, 2.22), xytext=(11, 3.08),
                arrowprops={"arrowstyle": "->", "color": GRAY, "lw": 1.2})
    ax.text(12, 2.65, "11 moves from U to V", fontsize=10, color=GRAY, va="center")
    ax.text(21, -.16, "21 − 91 = −70 = −7 × 10",
            ha="center", color=RED, fontsize=11)
    ax.set_xlim(-2.5, 27)
    ax.set_ylim(-.45, 5.55)
    ax.set_aspect("auto")
    ax.axis("off")
    fig.text(.075, .055,
             "At r = 10, U has no constant divisible by 7. At r = 11, the new constant 21 = 3p enters U.\n"
             "Because 7 divides n, subtracting n preserves divisibility by 7. This removes the selected-prime obstruction.",
             fontsize=10, color=GRAY)
    save(fig, "03_product_mechanism")


def prime_counts():
    fig, axes = plt.subplots(1, 2, figsize=(13, 6.9), sharex=True, sharey=True)
    fig.subplots_adjust(left=.115, right=.975, top=.78, bottom=.18, wspace=.4)
    fig.suptitle("Counting the missing copies of the prime", fontsize=19, y=.97)
    fig.legend(handles=[Patch(facecolor=BLUE, label="Inside the proved range"),
                        Patch(facecolor=RED, label="First excluded index")],
               ncol=2, loc="upper center", bbox_to_anchor=(.5, .91), frameon=False)
    labels = ["n", "V(0) − V(n)", "U(n)", "r!", "β(n,r)"]
    for ax, n, p, r_before, r_after in [(axes[0], 91, 7, 10, 11), (axes[1], 27, 3, 4, 5)]:
        before = quantities(n, p, r_before)["p_counts"]
        after = quantities(n, p, r_after)["p_counts"]
        yy = np.arange(len(labels))
        for values, offset, color in [(before, -.19, BLUE), (after, .19, RED)]:
            bars = ax.barh(yy+offset, values, height=.29, color=color, alpha=.9)
            for y0, v in zip(yy+offset, values):
                ax.text(v+.08, y0, str(v), va="center", fontsize=11)
        ax.axvline(vp(n, p), color=GRAY, lw=.9, ls=(0, (3, 3)), zorder=0)
        ax.set_title(f"n = {n}, p = {p}\nr = {r_before}  →  r = {r_after}", pad=15)
        ax.set_yticks(yy, labels)
        ax.tick_params(axis="y", labelleft=True, length=0)
        ax.set_ylim(4.6, -.7)
        ax.set_xlim(0, 4.55)
        ax.set_xticks([0, 1, 2, 3, 4])
        ax.set_xlabel(f"Number of factors of {p}", labelpad=11)
        ax.grid(axis="x", color=GRID, lw=.6)
        ax.set_axisbelow(True)
        ax.spines["left"].set_visible(False)
    fig.text(.075, .055,
             "The dashed line is the number of copies of p in n. In the proved range, β lies one copy below it.\n"
             "For n = 27, the entering factor 9 − 27 = −18 adds TWO copies of 3. Exact residues confirm zero at the shown endpoints.",
             fontsize=10, color=GRAY)
    save(fig, "04_prime_factor_counts")


def write_data():
    data = {
        "source_definition": "https://arxiv.org/html/1107.5709v1",
        "arithmetic": "Exact Python integers; beta and product values stored as decimal strings.",
        "residues": {},
        "product_comparisons": [],
    }
    for n, p, rmax in [(91, 7, 16), (27, 3, 8)]:
        rows = []
        for r in range(2, rmax+1):
            b = beta(n, r)
            local = p <= r and 2*r < 3*p+1 and 2*r+1 <= n
            if local:
                assert b % n != 0
                assert vp(b, p) == vp(n, p)-1
            rows.append({"r": r, "beta": str(b), "alpha": b % n,
                         "gcd": gcd(n, b), "in_local_theorem": local})
        data["residues"][str(n)] = {"p": p, "values": rows}
    for n, p, r in [(91,7,10), (91,7,11), (27,3,4), (27,3,5)]:
        d = quantities(n,p,r)
        for key in ["V0","Vn","delta_V","U_n","factorial_r","beta"]:
            d[key] = str(d[key])
        data["product_comparisons"].append(d)
    assert beta(91,10) % 91 == 78
    assert beta(91,11) % 91 == 0
    assert beta(91,13) % 91 == 7
    assert beta(27,4) % 27 == 9
    assert beta(27,5) == 41229 and beta(27,5) % 27 == 0
    (BASE / "figure_data.json").write_text(json.dumps(data, indent=2)+"\n")


if __name__ == "__main__":
    write_data()
    parameter_space()
    residue_landscape()
    product_mechanism()
    prime_counts()
    print("Generated four PNGs, four SVGs, and exact figure_data.json.")
