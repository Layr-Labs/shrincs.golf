-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.S2795.HalfBound
import ShrincsGolfCandidate.S2795.Tail
import ShrincsGolfCandidate.S2795.Cost
import ShrincsGolfCandidate.S2795.Digest
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Security
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open scoped BigOperators ENNReal
set_option exponentiation.threshold 1000
abbrev Salt : Type := ZMod (2 ^ 97)
noncomputable def ofQ (x : ℚ) : ℝ≥0∞ := ENNReal.ofReal (x : ℝ)
def histAt (sd : List GoodDigest) (p : HTPos) : Set Choice := {c | ⟨p, c⟩ ∈ sd}
def covL (sd : List GoodDigest) (g : GoodDigest) : Prop := covered g.pos.U (histAt sd g.pos) g.ch
def covDL (sd : List GoodDigest) (g : GoodDigest) : Prop := coveredD g.pos.U (histAt sd g.pos) g.ch
def HalfBad (sd : List GoodDigest) : Prop := ∃ p : HTPos, someHalf p.U (histAt sd p)
def RootBad (sd : List GoodDigest) : Prop := ∃ p : HTPos, someRoot p.U (histAt sd p)
theorem histAt_mono {a b : List GoodDigest} (h : ∀ y ∈ a, y ∈ b) (p : HTPos) : histAt a p ⊆ histAt b p := fun _ hc => h _ hc
theorem covL_mono (a b : List GoodDigest) (g : GoodDigest) (h : ∀ y ∈ a, y ∈ b) (c : covL a g) : covL b g :=
  covered_mono (histAt_mono h _) c
structure IsKey (S : Finset HTPos) (P : Prm Salt GoodDigest) : Prop where
  line : ∀ r i, P.line r i = r + (i : Salt)
  r0 : ∀ r, Pr[= r | P.r0Dist] = ((2 : ℝ≥0∞) ^ 97)⁻¹
  acc : P.accProb = ((wgt S * Fintype.card Choice * HMSG_MULT : Nat) : ℝ≥0∞) / 2 ^ 256
  dist : 0 < wgt S → ∀ g : GoodDigest, Pr[= g | P.dist] =
    if g.pos ∈ S then (g.pos.slot : ℝ≥0∞) / ((wgt S * Fintype.card Choice : Nat) : ℝ≥0∞) else 0
noncomputable def tape (P : Prm Salt GoodDigest) : ProbComp (List GoodDigest) := sampleList P.dist (LIFETIME + EARLY_CAP)
noncomputable def cE : ℝ≥0∞ := ofQ Sheet.c
def m2S : ℚ := 2 * Sheet.m2 1 Sheet.pw (Sheet.muLo + Sheet.muHi)
def WFacts (M : Nat) (B m₂ : ℝ≥0∞) : Prop :=
  ∀ (S : Finset HTPos) (P : Prm Salt GoodDigest), IsKey S P → M ≤ wgt S →
    MaxFormHyp P covL LIFETIME EARLY_CAP cE B ∧ Cov2Hyp P covL LIFETIME EARLY_CAP m₂
structure TableFacts : Prop where
  mean : ∀ k < 3, ∀ q ≤ 64, MeanLe (Sheet.own k) q (Sheet.at2 Sheet.Mt k q / 2 ^ 200)
  far : ∀ k < 3, ∀ i < 3, MeanLe (Sheet.own k) ([80, 96, 128].getD i 0) (Sheet.at2 Sheet.Mf k i / 2 ^ 200)
  pair16 : ∀ q ≤ 28, PairLe 16 q (Sheet.at2 Sheet.Pu 0 q / 2 ^ 320)
  pair32 : ∀ q ≤ 28, PairLe 32 q (Sheet.at2 Sheet.Pu 1 q / 2 ^ 320)
  pair64 : ∀ q ≤ 28, PairLe 64 q (Sheet.at2 Sheet.Pu 2 q / 2 ^ 320)
  path16 : ∀ q ≤ 28, PathLe 16 q (Sheet.at2 Sheet.Hc 0 q / 2 ^ 140) (Sheet.at2 Sheet.Lc 0 q / 2 ^ 165)
  path32 : ∀ q ≤ 28, PathLe 32 q (Sheet.at2 Sheet.Hc 1 q / 2 ^ 140) (Sheet.at2 Sheet.Lc 1 q / 2 ^ 165)
  path64 : ∀ q ≤ 28, PathLe 64 q (Sheet.at2 Sheet.Hc 2 q / 2 ^ 140) (Sheet.at2 Sheet.Lc 2 q / 2 ^ 165)
def FireFact : Prop := ∀ (S : Finset HTPos) (P : Prm Salt GoodDigest), IsKey S P → Sheet.Zw ≤ wgt S →
  ofQ Sheet.acc * expectedValue (tape P) (fun t => Pr[fun g => covL t g ∧ ¬ covDL t g | P.dist]) ≤ ofQ Sheet.fire
def hb : ℚ := (Sheet.npos 2 * 128 : Nat) * ((Sheet.LD * 36 : Nat) / (Sheet.Zm * 1024 : ℚ)) ^ 8 + 1 / 2 ^ 19
theorem halfBad_le (S : Finset HTPos) (P : Prm Salt GoodDigest) (hP : IsKey S P) (hM : Sheet.Zm ≤ wgt S) : Pr[HalfBad | tape P] ≤ ofQ hb := Half.halfBad_le_proof S P.dist hP.dist hM
theorem rootBad_le (S : Finset HTPos) (P : Prm Salt GoodDigest) (hP : IsKey S P) (hM : Sheet.Zm ≤ wgt S) : Pr[RootBad | tape P] ≤ ofQ (1 / 2 ^ 40) := Half.rootBad_le_proof S P.dist hP.dist hM
noncomputable def halfCost (P : Prm Salt GoodDigest) : ℝ≥0∞ := cE * (Pr[HalfBad | tape P] / 2 + Pr[RootBad | tape P])
def leafOf (l : Fin 4) (p : HTPos) : Fin 4 × Nat := (l, p.nat / 2 ^ htBitOffset l.val)
open Classical in
noncomputable def alive (fails : Set (Fin 4 × Nat)) : Finset HTPos := Finset.univ.filter fun p => ∀ l, leafOf l p ∉ fails
def pLeaf (l : Nat) : ℚ := 1 / 2 ^ Sheet.B l + (Sheet.q l / 10 ^ 7) ^ 14
def FailLaw {Env : Type} (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) : Prop :=
  ∀ F : Finset (Fin 4 × Nat), Pr[fun e => ∀ x ∈ F, x ∈ fails e | σ] ≤ ∏ x ∈ F, ofQ (pLeaf x.1.val)
theorem alive_tail {Env : Type} (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) (h : FailLaw σ fails) :
    Pr[fun e => wgt (alive (fails e)) < Sheet.Zm | σ] ≤ ofQ (1 / 2 ^ 24) ∧
    Pr[fun e => wgt (alive (fails e)) < Sheet.Zw | σ] ≤ ofQ (1 / 2 ^ 160) := Tail.core σ fails h
theorem sheet_params : Sheet.Z = Z_POS ∧ Sheet.LD = LIFETIME + EARLY_CAP ∧ Sheet.T_MSG = HMSG_T ∧ Sheet.K_MSG = HMSG_K ∧ Sheet.Q2 = HMSG_Q2 ∧
    Sheet.keygen = KEYGEN_COMPS ∧ Sheet.KH = K_HIT_144 ∧
    ∀ l < 4, Sheet.N l = htN l ∧ Sheet.L l = htL l ∧ Sheet.w l = htW l ∧ Sheet.V l = htV l ∧ Sheet.NX l = N_HTX l ∧ Sheet.CT l = htCarryT l ∧
      Sheet.CR l = htMaxCtr l := by decide +kernel
theorem sheet_acc : Sheet.acc = (Z_POS * (2 ^ 52 * 173 * 167 * 47 ^ 12 * 143) * HMSG_MULT : Nat) / 2 ^ 256 := by decide +kernel
end ShrincsGolfCandidate.S2795.Security
