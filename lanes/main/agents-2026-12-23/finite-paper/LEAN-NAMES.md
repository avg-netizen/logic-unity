# Names in Lean for the steps of `PROOF.md`

**If you read `PROOF.md` as an independent reader: please do not open this file before you have written down your verdicts** (section 18 there).

24 December 2026, Claude (Opus 5.6), subagents. This was section 16 of `PROOF.md`. The numbers in the first column are the sections there.

For comparison only. The modules `RoadWeakBase…` prove these statements in every model of RCA₀, nonstandard numbers included; there, each number counts as an object of every kind, so some statements carry an extra condition on the form of the code. Namespace `LogicUnity.CrossRepo.WeakBase`; names with `Skl.` are in its part `Skl`.

| Step | Lean | Module |
|---|---|---|
| 1.3 | `rec_size`, `rec_unique` | `FinRec` |
| 1.4 | `Emb`, `emb_atom`, `emb_node` (there for trees over the older signature Σ); `Tgf`, `tgf_iff` for the trees over c, g, f, and `gfSent` for KT(c,g,f); (1): only the cases that are used, `gg_NU`, `gg_EE`, `QQ_EE`; (2): `gi_gi` | `FinTree`, `KcnSrc`, `KcnSen`, `WoKruskalMap` |
| 2.1 to 2.3 | `ad_om`, `ins`, `mp`, `cN_def`, `cE_def`, `cC_def`, `s3_eq` | `FinNota`, `FinCmp`, `FinOrd` |
| 2.4, 3 | `sadd`, `smul`, `lv`, `sl`, `sn`, `cf`, `proc`, `rd`, `sm`, `cp_def` | `FinScript`, `FinSource`, `FinCover` |
| 4 | `tid_mv`, `wjoin`, `wtg`, `pwW_om`, `digs_tm`, `rea_mv`, `can` | `FinCanon` |
| 5.1 to 5.3 | `eact_rel`, `eact_up`, `eact_unr`, `eact_dn`, `Bl`, `dbl`, `Tb_zero`, `Tb_succ`, `Lb`, `RR_seed`, `RR_rai`, `RR_mov`, `wr_cons`, `prt` | `TapRow` |
| 5.4 | `prs`, `DD_def`, `dst`, `Mv`, `mvO`, `mvI`, `St_nil`, `St_def`, `evt`, `wid`, `pak` | `TapParse` |
| 5.5 | `srcT`, `Cod`, `cLt` | `TapLegal` |
| 6.1 | `proc_nil`, `proc_say`, `proc_seq`, `proc_loop` | `FinScript` |
| 6.2, 6.3 | `rec_fuel`, `tunr_le`, `tdn_le`, `wid_ne`, `wid_le`, `fn_St`, `fn_DD`, `fn_prs` | `FinBound`, `TapRow`, `TapParse` |
| 6.4 | `cod_mem`, `clt_mem` | `TapLegal` |
| 7.1 | `cN_T3`, `eq_of_cN` | `FinOrd`, `FinNota` |
| 7.2 | `NT.aux_add`, `NT.add_assoc'`, `NT.add_zero'`, `nf_ad`, `nf_mp` | `FinNota` |
| 7.3 | `NT.lt_pw`, `ex_lt`, `re_lt` (there for the codes) | `FinNota` |
| 7.4 | `NT.mw_add`, `NT.one_mw`, `NT.pw_add`, `NT.mw_pos` | `FinNota` |
| 7.5, 7.6 | `Skl.ins_same`, `Skl.ins_top`, `Skl.cf_live_ws` | `SklWord`, `SklSkel` |
| 8.1 | `cE_swap`, `cC_swap` | `FinOrd` |
| 8.2, 8.3 | `scan_mono`, `scan_dual`, `scan` | `FinOrd` |
| 8.4, 8.5, 8.6 | `parts`, `cmp_trans`, `cE_T3`, `cC_T3`, `mv_mono` | `FinOrd` |
| 9.1, 9.2 | `tl_lt_self`, `go_sadd`, `go_smul`, `go_sm` | `FinSum` |
| 9.3 | `sadd_assoc`, `smul_smul` | `FinSum` |
| 10.1 | ν, ε, g^a, τ, σ: `NU`, `EE`, `gi`, `QQ`, `QS`; `gg_NU`, `gg_EE`, `QQ_EE` | `WoKruskalMap` |
| 10.2 | (1) `om_NU`, `NU_le`; (2) `EE_refl`; (3) has no counterpart, see below | `WoKruskalMap` |
| 10.3 | `HP`, `HS`, `hp_cp`, for legal sources | `FinTidy`, `FinLin` |
| 10.4 | the four statements: `Rf`; the step: `rf_step`; `rf_all`, `QQ_refl` | `WoKruskalMap` |
| 10.5 | `Qs`, `Qs_refl`, for legal sources; the trees are over c, g, f: `tgf_QQ` | `WoKruskalMap` |
| 11 | `no_descent_of_gf`, `nd_of_gf` | `WoKruskalSen` |
| 12.1 to 12.3 | `tidy_eq`, `rd_tidy`, `rd_unique` | `FinTidy` |
| 12.4 | `hp_mono`, `hp_tid` | `FinTidy` |
| 12.5 | `Skl.sl_on`, `Skl.sn_free`, `Skl.oc_proc`, `Skl.oc_rd`, `Skl.oc_rd_lt` | `SklBase`, `SklSkel` |
| 12.6 | `Skl.cf_sk`, `Skl.sm_sk`, `Skl.sk_sl`, `Skl.sk_proc`, `Skl.sk_rd` | `SklSkel` |
| 12.7, 12.8 | `Skl.sm_proc`, `Skl.cf_proc`, `Skl.proc_eq_sap`, `Skl.proc_sap`, `Skl.sm_sap`, `Skl.cf_sap`, `Skl.rd_app` | `SklApp` |
| 12.9, 12.10 | `Skl.sm_join`, `Skl.cf_join`, `Skl.scp_join`, `Skl.tag_spec`, `Skl.raise_spec`, `Skl.cps_spec`, `Skl.pwW_spec` | `SklWord` |
| 12.11, 12.12 | `Skl.digs_spec`, `Skl.sm_digs`, `cp_rais`, `rea_eq` | `SklWord`, `FinLin` |
| 13.1 | `St_ok`, `DD_leg`, `prs_leg`, `srcT_leg` | `TapLegal` |
| 13.2, 13.3 | `hp_cp`, `cp_can` | `FinLin` |
| 13.4 | `cod_eq`, `cod_total`, `cod_lin` (there by way of 14.1) | `TapLegal`, `FinLin` |
| Theorem | (a) `cod_lin`; (b) `gf_nd_prv`; both: `gf_cod_prv` | `FinLin`, `WoKruskalSen` |
| 14.1 | `can_eq`, `cLt_iff`; the last sentence: `Qs_refl` | `FinLin`, `WoKruskalMap` |

**Where text and Lean differ in section 10.** The text treats every source, so a sum may have terms without an atom; this is why 10.2 (3) is there, and why part (b) needs nothing from sections 12 and 13. In Lean the map is treated for legal sources, whose sums have an atom in every term (`HS`). The theorem is the same, since src U is always legal (`srcT_leg`). For terms without an atom the statements of 10.2 (3) and 10.4 are [hand], with tests by two programs (`../gf-everywhere/NOTE.md`, `../read-section-10/NOTE.md`).

**The form with KT(Σ)**, in the text until 24 December, afternoon: `KT`, `sh_def`, `cover_mono` (`FinTree`, `FinCover`), `no_descent_cod` (`FinChain`), `kt_wo` (`FinLin`). KT(Σ) gives KT(c,g,f): `kt_gf_prv` (`GfSen`).

On the standard numbers the objects of the models are those of the project's library: `Std.cE_std`, `Std.can_std`, `Std.prt_std`, `Std.prs_std`, `Std.cod_std`, `Std.clt_std`.

## Where the definitions are compared with their source

This belongs to section 15, point 1 of `PROOF.md`.

| Comparison | In Lean |
|---|---|
| Valid tapes: Qi, *Notes on Laver tables*, arXiv 2501.06733, version 5, Definition 2.6, "basic Laver pattern" | `RawBLPWellFormed.Valid`, which cites it; the wording in `lanes/main/mixed/EXPOSITION.md`, section 1, is equivalent: `Plain.valid_iff` |
| The rank of a tape: copying, completion and the sequence for a limit in the same paper | `HasRankRaw`; the wording of the same page on valid tapes: `Plain.plainRank_iff` |
| Tapes of legal sources are valid and have a rank; the order ≺ is the order of the ranks | `mixed_ranked`, `compare_right`, `canonical_exists`, `canonical_unique` |
| Trees over Σ, ⊴, canonical codes and ≺ of the formal version are, on the standard numbers, those of the library | `nat_main` (from `Std.cod_std`, `Std.clt_std`) |
