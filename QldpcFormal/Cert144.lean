/-
  QldpcFormal/Cert144.lean
  ========================
  Pure Init-only Lean 4.34.0 machine-checked formal certificate for the
  IBM Gross code [[144, 12, 12]] (codes/144-12-12.json, checks_sha256:
  26a8abbca98e650185b3a9518cc0eaee51fe42910895375217a626781256b678).

  Zero Mathlib, zero sorry, zero native_decide, zero Lean.ofReduceBool.
  Every computational obligation is reduced inside the Lean 4 kernel (`by decide`)
  and composed with the formally proved soundness theorems in `QldpcFormal.Core`.
-/
import QldpcFormal.Core
import QldpcFormal.Cert144Data

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QldpcFormal.Cert144

open QldpcFormal

theorem h_commute_bool : cssCommuteBool HX HZ = true := by decide
theorem h_commute : CssCommute HX HZ := cssCommute_of_bool h_commute_bool

theorem h_tables_bool : tablesMatchBool 144 72 72 3 HX HZ cmtZ cctZ qmtZ cmtX = true := by decide
theorem h_tables : TablesMatch 144 72 72 3 HX HZ cmtZ cctZ qmtZ cmtX := tablesMatch_of_bool h_tables_bool

theorem h_oddZ_bool : checkRangeBool 144 (fun q => Nat.beq (colCount HZ q % 2) 1) = true := by decide
theorem h_oddZ : ∀ q, q < 144 → colCount HZ q % 2 = 1 := by
  intro q hq
  have h := checkRangeBool_true 144 _ h_oddZ_bool q hq
  exact Nat.eq_of_beq_eq_true h

theorem h_autGens_bool :
    autGens.all (fun p => isPermBool 144 p && preservesRowsBool p HX HX && preservesRowsBool p HZ HZ) = true := by
  decide

theorem h_autGens :
    ∀ p ∈ autGens, IsPerm 144 p.f p.finv ∧ PreservesRows 144 p.f HX HX ∧ PreservesRows 144 p.f HZ HZ := by
  intro p hp
  have h := List.all_eq_true.mp h_autGens_bool p hp
  simp only [Bool.and_eq_true] at h
  have hpPerm := isPerm_of_bool 144 p h.1.1
  exact ⟨hpPerm, preservesRows_of_bool hpPerm h.1.2, preservesRows_of_bool hpPerm h.2⟩

theorem h_trans_bool :
    checkRangeBool 144 (fun q => Nat.beq (applyWordIdx autGens (orbitWords.getD q []) 0) q) = true := by
  decide

theorem h_trans : ∀ q, q < 144 → applyWordIdx autGens (orbitWords.getD q []) 0 = q := by
  intro q hq
  have h := checkRangeBool_true 144 _ h_trans_bool q hq
  exact Nat.eq_of_beq_eq_true h

theorem h_zx_bool :
    (isPermBool 144 zxSwap && preservesRowsBool zxSwap HX HZ && preservesRowsBool zxSwap HZ HX) = true := by
  decide

theorem h_zx :
    IsPerm 144 zxSwap.f zxSwap.finv ∧ PreservesRows 144 zxSwap.f HX HZ ∧ PreservesRows 144 zxSwap.f HZ HX := by
  have h := h_zx_bool
  simp only [Bool.and_eq_true] at h
  have hpPerm := isPerm_of_bool 144 zxSwap h.1.1
  exact ⟨hpPerm, preservesRows_of_bool hpPerm h.1.2, preservesRows_of_bool hpPerm h.2⟩

theorem h_rrefX_bool : rrefWitnessOk 144 66 HX rrefBX pivsX coeffsBX = true := by decide
theorem h_rankX : HasExactRank 144 HX 66 := hasExactRank_of_rref h_rrefX_bool

theorem h_rrefZ_bool : rrefWitnessOk 144 66 HZ rrefBZ pivsZ coeffsBZ = true := by decide
theorem h_rankZ : HasExactRank 144 HZ 66 := hasExactRank_of_rref h_rrefZ_bool

theorem h_replay_W10 :
    (replayLoop 72 72 3 cmtZ cctZ qmtZ cmtX 256 0 0 1 ((Nat.shiftLeft 1 144) - 2)
      (getTable qmtZ mask128 128 0) 9 0 0 streamW10).isOk = true := by
  decide

theorem h_dist_lb :
    (∀ v : Vec, IsLogical 144 HX HZ v → 12 ≤ hammingWeight 144 v) ∧
    (∀ v : Vec, IsLogical 144 HZ HX v → 12 ≤ hammingWeight 144 v) :=
  css_exact_distance_of_stream (W := 10) (fuel := 256)
    (by decide) (by decide) (by decide)
    h_commute h_tables h_oddZ h_autGens h_trans h_zx h_replay_W10

theorem h_witnessX_ker_bool : HZ.all (fun r => !rowParity r (rowVec witnessX)) = true := by decide
theorem h_witnessX_wt : hammingWeight 144 (rowVec witnessX) = 12 := by decide
theorem h_witnessX_mismatch :
    rowVec witnessX mismatchX ≠ xorComb rrefBX (pivsX.map (fun p => rowVec witnessX p)) mismatchX := by decide

theorem h_witnessX_logical : IsLogical 144 HX HZ (rowVec witnessX) := by
  refine ⟨fun r hr => ?_, not_inRowSpace_of_rref_mismatch h_rrefX_bool mismatchX (by decide) h_witnessX_mismatch⟩
  have h := List.all_eq_true.mp h_witnessX_ker_bool r hr
  simpa using h

theorem h_witnessZ_ker_bool : HX.all (fun r => !rowParity r (rowVec witnessZ)) = true := by decide
theorem h_witnessZ_wt : hammingWeight 144 (rowVec witnessZ) = 12 := by decide
theorem h_witnessZ_mismatch :
    rowVec witnessZ mismatchZ ≠ xorComb rrefBZ (pivsZ.map (fun p => rowVec witnessZ p)) mismatchZ := by decide

theorem h_witnessZ_logical : IsLogical 144 HZ HX (rowVec witnessZ) := by
  refine ⟨fun r hr => ?_, not_inRowSpace_of_rref_mismatch h_rrefZ_bool mismatchZ (by decide) h_witnessZ_mismatch⟩
  have h := List.all_eq_true.mp h_witnessZ_ker_bool r hr
  simpa using h

/-- Main formal theorem: the [[144, 12, 12]] IBM Gross code (`codes/144-12-12.json`)
    commutes (`H_X H_Z^T = 0`), has exact GF(2) ranks `rank(H_X) = 66` and `rank(H_Z) = 66`
    (so `k = 144 - 66 - 66 = 12`), has exact X-distance `d_X = 12` and exact Z-distance `d_Z = 12`. -/
theorem gross_144_12_12_exact_css_certificate :
    CssCommute HX HZ ∧
    HasExactRank 144 HX 66 ∧
    HasExactRank 144 HZ 66 ∧
    (∀ v : Vec, IsLogical 144 HX HZ v → 12 ≤ hammingWeight 144 v) ∧
    (∃ v : Vec, IsLogical 144 HX HZ v ∧ hammingWeight 144 v = 12) ∧
    (∀ v : Vec, IsLogical 144 HZ HX v → 12 ≤ hammingWeight 144 v) ∧
    (∃ v : Vec, IsLogical 144 HZ HX v ∧ hammingWeight 144 v = 12) :=
  ⟨h_commute,
   h_rankX,
   h_rankZ,
   h_dist_lb.1,
   ⟨rowVec witnessX, h_witnessX_logical, h_witnessX_wt⟩,
   h_dist_lb.2,
   ⟨rowVec witnessZ, h_witnessZ_logical, h_witnessZ_wt⟩⟩

#print axioms gross_144_12_12_exact_css_certificate

end QldpcFormal.Cert144
