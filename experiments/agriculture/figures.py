import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.collections import PatchCollection
from matplotlib.patches import Rectangle
from scipy.spatial import ConvexHull


def overview(groups, path):
    fig = plt.figure(figsize=(10, 5.3), layout="constrained")
    grid = fig.add_gridspec(2, 3, width_ratios=(1, 1, 1.5))
    tiles = []
    for i, idx in enumerate((13, 14, 16, 9)):
        ax = fig.add_subplot(grid[i // 2, i % 2])
        g = groups[idx]
        s = g["full_s"]
        size = g["plot_size"]
        values = g["full_log_y"] - g["full_log_y"].mean()
        patches = [Rectangle(xy - size / 2, *size) for xy in s]
        tiles.append(
            PatchCollection(patches, array=values, cmap="RdBu_r", rasterized=True)
        )
        ax.add_collection(tiles[-1])
        ax.autoscale()
        ax.set_aspect("equal")
        ax.set_title(f"{g['id']}  {g['dataset'].split('.')[0].capitalize()}")
        ax.set(xlabel="Easting (m)", ylabel="Northing (m)")
    lim = max(max(abs(t.get_array())) for t in tiles)
    for t in tiles:
        t.set_clim(-lim, lim)
    fig.colorbar(
        tiles[0],
        ax=fig.axes.copy(),
        orientation="horizontal",
        shrink=0.8,
        label="Centered log yield",
    )
    ax = fig.add_subplot(grid[:, 2])
    area = [ConvexHull(g["s"]).volume for g in groups]
    n = [len(g["s"]) for g in groups]
    aspect = [
        np.ptp(g["s"], axis=0).max() / np.ptp(g["s"], axis=0).min() for g in groups
    ]
    dots = ax.scatter(area, n, c=aspect, cmap="viridis")
    ax.set(xscale="log", xlabel="Field area (m²)", ylabel="Retained plots")
    fig.colorbar(dots, ax=ax, label="Aspect ratio", orientation="horizontal")
    fig.savefig(path)
    plt.close(fig)


def reuse(table, path):
    fig, (a, b) = plt.subplots(1, 2, figsize=(10, 5.4), layout="constrained")
    methods = table.method.unique()
    colors = ["black", "#287d83", "#466aaa", "#b46332"]
    labels = ["Exact", "CAMEL 1", "CAMEL 2", "CAMEL 3"]
    for j, (name, color, label) in enumerate(zip(methods, colors, labels)):
        section = (
            table[(table.method == name) & (table.J != 23)]
            .set_index(["J", "prior"])
            .loc[
                [
                    (n, p)
                    for n in (4, 8, 24)
                    for p in ("P0", "P_short", "P_long", "P_nugget")
                ]
            ]
        )
        y = np.arange(12) + (j - 1.5) * 0.13
        a.errorbar(
            section.RE,
            y,
            xerr=np.array(
                [section.RE - section.RE_lower, section.RE_upper - section.RE]
            )
            if j == 0
            else None,
            fmt="o",
            color=color,
            ms=3,
            label=label,
        )
    a.set_yticks(
        np.arange(12),
        [
            f"J={n}  {p}"
            for n in (4, 8, 24)
            for p in ("Baseline", "Short range", "Long range", "Larger nugget")
        ],
    )
    a.invert_yaxis()
    a.set_xlabel("Relative precision on the Iyer layout")
    a.legend(fontsize=8)
    base = table[table.prior == "P0"].pivot(
        index="case", columns="method", values="mean_rho_metres"
    )
    delta = base.loc[base.index.str.startswith("omit_")] - base.loc["full"]
    for name, color in zip(methods[1:], colors[1:]):
        b.scatter(delta["exact"], delta[name], color=color, s=14)
    lim = [delta.min().min(), delta.max().max()]
    b.plot(lim, lim, "k--", lw=0.8)
    b.set_aspect("equal")
    b.set(
        xlabel="Exact change in mean range (m)", ylabel="CAMEL change in mean range (m)"
    )
    fig.savefig(path)
    plt.close(fig)
