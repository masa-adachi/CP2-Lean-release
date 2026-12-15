# Research history and translated prompts

> **All rights reserved.** The research records in this directory are excluded from the Apache License that covers the project code.

> **Verification status.** The chronology describes exploratory work as it stood at each date. Some claims in that work remain unverified. The [English proof guide](../../Version09.md) gives the statements formalized in Lean, their hypotheses, and the differences from the original manuscript. The [Lean declarations](../../Levi/ManuscriptConclusion.lean) give the exact formulations.

[Main proof manuscript (PDF)](Exceptional-minimal-sets-and-Levi-flats-in-CP2.pdf) · Research draft for independent verification. The [Lean proof guide](../../Version09.md) explains the coordinate changes in Section 7 and the alternative argument used in Section 8.

[English paper reconstructed from Lean (PDF)](CP2-Lean-Proof-en.pdf) · [LaTeX source](CP2-Lean-Proof-en.tex). This exposition follows the curvature obstruction, the holomorphic extension of the plaque direction, and the rational-slope argument used for the two main declarations. It links the proof steps to the Lean source.

[Alternative proof using cone metrics on a pencil of lines (PDF)](Cone_metrics_Levi_flats.pdf). This research draft treats compact nonsingular real-analytic invariant hypersurfaces. The [cone-metric proof guide](../../ConePencil.md) describes the hypotheses and the corresponding formal statements.

[English research history (PDF)](research-history.pdf) · [XeLaTeX source](research-history.tex) · [CP2-Lean 0.10 release notes](../../Version10.md)

The English history follows the investigation from 4 November through 14 December 2026. It places **50 translated prompts from the researcher** alongside the work in progress when each question was asked. All times are in Japan (JST). The PDF contents page links to each dated entry.

| Date | Page | Prompts | Discussion and record |
|---|---:|---|---|
| 4–24 Nov | 2 | P01–P07 | The normal bundle and the curvature bound |
| 25–30 Nov | 3 | P08–P12 | Holomorphic forms and topology |
| 3–5 Dec | 4 | P13–P17 | The search on fake projective planes |
| 7 Dec | 5 | P18–P25 | Launching the parallel investigation |
| 8 Dec | 6 | P26–P27 | The report after 25 versions |
| 9–10 Dec | 7 | — | The Colab research system and the API |
| 10–11 Dec | 8 | — | From the topology report to the residue audit |
| 12 Dec, 06:55–08:58 | 9 | P28–P30 | Two surfaces and a common sign question |
| 12 Dec, 09:27–09:50 | 10 | P31–P34 | Smoothness and minimal sets |
| 12 Dec, 11:21–23:36 | 11 | P35–P39 | The first Lean files and the two theorems |
| 13 Dec, 00:10–05:52 | 12 | P40–P42 | Metric gluing and independent proof checks |
| 13 Dec, 06:33–08:59 | 13 | — | The curvature integral and extension |
| 13 Dec, 09:45–21:37 | 14 | P43–P47 | Proof reconstruction and linear alternatives |
| 14 Dec | 15 | P48–P50 | The archive and the cone metric proof |

Pages 7–9 describe the Python research system run in Google Colab through the OpenAI Responses API. The 25 versions of the earlier research log and the subsequent software releases have separate histories. The account follows the third-round topology proposal into the independent Baum–Bott audit and records what that test left open. Sources [19]–[20] identify the run reports. The history omits automated prompts and relayed instructions.

The search for examples on fake projective planes appears on 4–5 December. The entries for 12 December trace how Parts I–V of that investigation informed the work on the complex projective plane. The Lean results here concern the complex projective plane only. Sources [13]–[16] identify the separate materials on fake projective planes.

The project record attributes the original −22 curvature results to **Claude Fable 5.2**, accessed through the free Team plan for scientists. It records that the later results on exceptional minimal sets and smooth Levi-flat hypersurfaces were obtained using **Astra 6.3** during a limited-time ChatGPT Pro discount campaign.
