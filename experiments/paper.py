import argparse
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import pandas as pd
from agriculture.figures import reuse
from common import INPUTS, write_table


def gaussian(data):
    keys = ["J", "arm", "sequence", "fit_id"]
    expected = pd.MultiIndex.from_product(
        [[10, 30, 100, 300, 1000, 3000], ["dependent", "fixed"], range(40), range(3)],
        names=keys,
    )
    index = data.set_index(keys).index
    if (
        not index.is_unique
        or not expected.difference(index).empty
        or len(index) != len(expected)
    ):
        raise ValueError(
            "Expected six group counts, two schedules, 40 sequences and three fits."
        )
    ref = data.drop_duplicates(["J", "sequence"]).groupby("J").d_EG.median()
    main = (
        data.query("arm=='dependent'").groupby("J")[["d_LE", "d_LG", "shift"]].median()
    )
    fixed = data.pivot_table(
        index="J", columns="arm", values=["d_LE", "e_mu"], aggfunc="median"
    )
    fixed.columns = ["_".join(pair) for pair in fixed.columns]
    return main.join(ref)[
        ["d_EG", "d_LE", "d_LG", "shift"]
    ].reset_index(), fixed.reset_index()


def repeats(data):
    return (
        data.groupby(["method", "layout"], sort=False)
        .tv.agg(median="median", p90=lambda x: x.quantile(0.90))
        .reset_index()
    )


def main():
    p = argparse.ArgumentParser(
        description="Rebuild the paper tables from individual evaluation records."
    )
    p.add_argument("--inputs", type=Path, default=INPUTS / "estimates")
    p.add_argument("--output", type=Path, default=Path("output/paper"))
    a = p.parse_args()

    def read(name):
        return pd.read_csv(a.inputs / (name + ".csv"))

    sim, fixed = gaussian(read("gaussian"))
    fields = read("fields")
    block = fields.J.map(
        {
            24: "Full field set",
            4: "Nested subsets",
            8: "Nested subsets",
            23: "Leave-one-field-out",
        }
    )
    field_summary = (
        fields.groupby(block, sort=False)
        .agg(max_TV=("tv", "max"), max_mean_g_error=("max_g_error", "max"))
        .rename_axis("analysis")
        .reset_index()
    )
    prediction = (
        read("prediction")
        .groupby("method", sort=False)
        .agg(mean_CRPS=("CRPS", "mean"), covered95=("covered", "sum"))
        .reset_index()
    )
    observed = (
        read("comparison_real")
        .groupby("method", sort=False)
        .tv.agg(["min", "max"])
        .reset_index()
    )
    simulated = repeats(read("comparison_simulation"))
    ablation = read("ablation")
    med = ablation.groupby(["layout", "method"]).tv.median().reset_index()
    med["training"] = med.method.str[0].map({"A": "Augmented", "C": "Original"})
    transfer = med.groupby(["layout", "training"]).tv.agg(["min", "max"]).reset_index()
    for name, data in [
        ("gaussian", sim),
        ("fixed_learner", fixed),
        ("field_reuse", field_summary),
        ("prediction", prediction),
        ("observed_comparison", observed),
        ("simulated_comparison", simulated),
        ("layout_ablation", transfer),
    ]:
        write_table(data, a.output / (name + ".csv"))
        print(
            f"\n{name}\n{data.to_string(index=False, float_format=lambda v: f'{v:.4f}')}"
        )
    fig, ax = plt.subplots(figsize=(5, 3.7), layout="constrained")
    ax.plot(sim.J, sim.d_LE, "o-", label="Learned to exact")
    ax.plot(sim.J, sim["shift"], "s--", label="Score-based shift")
    ax.set(xscale="log", xlabel="Number of groups", ylabel="Median total variation")
    ax.legend()
    fig.savefig(a.output / "score_shift.pdf")
    plt.close(fig)
    reuse(fields, a.output / "field_reuse.pdf")


if __name__ == "__main__":
    main()
