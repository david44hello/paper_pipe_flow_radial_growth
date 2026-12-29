# Radial Velocity in Linearized Pipe Flow Can Grow by the Cube Root of the Reynolds Number at Prescribed Times

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/WGDCS.SSWPH  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25762489  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25672145

## Abstract

We study small disturbances of laminar flow in a circular pipe with no-slip walls at high Reynolds number Re. For every fixed nonzero axial frequency and every fixed a > 0 we construct axisymmetric initial disturbances without swirl, of unit L² norm, for which the radial velocity of the linearized flow has L² norm at least c Re^(1/3) at time a Re^(1/3), for all sufficiently large Re and with c > 0 independent of Re. This disproves the bound on the radial velocity, uniform in the Reynolds number, that we conjectured in an earlier paper. The bound conjectured there for the full velocity remains open. For each axial frequency k we test ik times the azimuthal vorticity amplitude against a fixed smooth function supported away from the axis and the wall. We compute the leading term of the operator norm of this observation, and for oscillatory initial data we expand it to arbitrary order. The estimates are uniform on compact sets of nonzero axial frequencies and give examples of finite energy in an infinite pipe. The growth comes from the classical Orr mechanism, in which the shear undoes an initial tilt of the disturbance. The proof tests the vorticity equation in the interior of the pipe against localized solutions of the adjoint problem, and it needs no boundary condition for the vorticity. For comparison, we give a short proof that, by the classical lift-up effect, solutions of the full nonlinear equations that do not depend on the axial variable can make an excursion of fixed L² size from smooth data of size C/Re and then decay.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_pipe_flow_radial_growth/tree/main/lean

Partial proof for version 2 of the paper: all eight mapped declarations (Theorem 1.1, Corollary 1.2, Lemma 2.1, and Proposition 4.1; 0 unconditional, 8 conditional) are formalized in Lean 4 (`v4.37.1`) using only Lean's three standard axioms, with no `sorry`, no custom axioms, and no external computer checks, verified against `lean/PipeRadialGrowthChallenge.lean` with `lake comparator` and independently checked with `nanoda`. Theorem 1.1 and Lemma 2.1 are proved over smooth compactly supported radial core data `C^∞_c(0, 1)` with real cutoff `ζ` from the typed modal Stokes and reverse-time Dirichlet heat interface `ModalLinearFlow` (the completion extension to all `u(0) ∈ H_k` is not separately formalized here); Corollary 1.2 and Proposition 4.1 additionally assume three openly disclosed short PDE steps of this paper's own proof inside typed hypothesis structures (`PipeLinearEvolution.evolPeriodic_mode` and `evolInfinite_band` for modal radial evolution without deriving 3D-to-1D decoupling from `(1.1)`, and the post-cancellation 2D energy-derivative identities in `AxiallyIndependentNSSystem.solve` and `IsGlobalStrongAxIndepPertNS.trans_energy`/`axial_energy`). See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact statements, hypotheses, scope notes, and verification instructions.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_pipe_flow_radial_growth/

## Contents

- `paper/pipe_radial_growth_v2.pdf`: the paper (v2, 6 pages).
- `paper/pipe_radial_growth_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `licenses/`: required license texts for earlier or third-party material.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. All rights reserved.
- Earlier public files and adapted portions listed by path or revision in `NOTICE` retain their original Apache-2.0 terms (see `NOTICE` and `licenses/Apache-2.0.txt`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_pipe_flow_radial_growth/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_pipe_flow_radial_growth/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 01:15:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981768** (`2026-12-27 01:22:09 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_pipe_flow_radial_growth/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_pipe_flow_radial_growth/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 17:16:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982201** (`2026-12-29 18:13:42 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_pipe_flow_radial_growth/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_pipe_flow_radial_growth/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (28 files: Lean 4 formalization in `lean/`) | RFC 3161 (DigiCert): `2026-12-29 16:48:51 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 16:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
