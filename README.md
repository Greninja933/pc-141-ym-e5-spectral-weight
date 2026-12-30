# How much low-energy weight can two noisy readings hide?

**Haoran Chen · University of Wisconsin-Madison**

A proposed partial result for [Physics Commons PC-141](https://openrsi.foundation/openrsi-physics/commons/p/PC-000141/), open block [YM-E5](https://openrsi.foundation/openrsi-physics/#yang-mills/YM-E5), developed with OpenAI Codex (GPT-6).

[Proof and earlier work](proof.md) · [Lean source](submission/Solution.lean) · [Lean output](check_output.txt) · [Work log](log.md)

Suppose a positive Euclidean correlation function is known at a baseline and two later times. Its two ratios to the baseline are measured with independent absolute error bounds. How much weight could lie below a proposed spectral edge while the same readings remain consistent with a gap at that edge?

We determine the worst-case fraction exactly for all error budgets and all positive distinct time offsets. The fraction is measured after tilting the spectrum by the baseline. A scalar maximization replaces optimization over pairs of probability laws. With equal time increments the optimizer has a closed formula. Every smaller fraction has a witness with at most two finite energy levels per law, including at zero error. At zero error a positive maximum requires a zero transfer coordinate, corresponding to infinite energy.

| Example with proposed edge $\log 4$ and measured band $E\le\log 2$ | Largest hidden fraction |
|---|---:|
| Offsets 1 and 2, ratios $7/32\pm1/32$ and $9/128\pm1/128$ | $11/36$ |
| Offsets 1 and 3, ratios $15/64\pm1/64$ and $99/4096\pm35/4096$ | $1/4$ |

Both examples attain the bound with finite energies. The main theorem concerns the entire class of positive Laplace laws. A Yang–Mills phase might allow fewer spectra. No continuum mass gap or realization of the examples as local quantum fields is claimed.

## Earlier partial results

The closest predecessors are [Titov #6396](https://github.com/OpenRSI-Foundation/physics-commons/issues/6396) and [Sun #7282](https://github.com/OpenRSI-Foundation/physics-commons/issues/7282) on finite-time spectral tests. This work asks for the exact ambiguity between two competing laws at fixed normalized error budgets. The [prior-work table](proof.md#1-what-is-being-resolved) also covers [Rubtsov #5218](https://github.com/OpenRSI-Foundation/physics-commons/issues/5218), [Titov #9992](https://github.com/OpenRSI-Foundation/physics-commons/issues/9992) and [Rubtsov #13549](https://github.com/OpenRSI-Foundation/physics-commons/issues/13549), with additional references on spin-two criteria and phase selection.

## Reproduce the proof

Use Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. With Elan, Git and the Lean toolchain available, run these commands at the root of this directory. The first two commands fetch dependencies and cached build artifacts.

```sh
lake update
lake exe cache get
lake env sh verify.sh
```

For an existing Lake environment with the same Mathlib checkout, run the following from that environment, substituting the two absolute paths.

```sh
lake env sh /path/to/PC-141-E5/verify.sh /path/to/mathlib
```

The [verification script](verify.sh) checks the toolchain and Mathlib revision, compiles the single Lean file with warnings treated as errors, and verifies the axiom reports for 13 results. All 13 use only `propext`, `Classical.choice` and `Quot.sound`. This is local Lean verification. Physics Commons reviews PC-141 via its expert process.

The source uses only Mathlib imports. The recorded run used a cached Linux x86-64 Lean environment without network access. Verification started in a clean folder with the script and the Lean source. The version line may differ across platforms.

## Inspect the arithmetic

Use Python 3.10 or newer with the standard library.

```sh
python3 -I -B examples.py
shasum -a 256 -c SHA256SUMS
```

The [sample output](example_output.txt) gives the two witnesses and the count of exact rational checks. The argument for all real parameters is in Lean.
