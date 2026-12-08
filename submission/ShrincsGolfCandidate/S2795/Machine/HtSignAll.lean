import ShrincsGolfCandidate.S2795.Machine.HtSignEnds

/-! # Lane S3: the four layers of `ht_sign` -/

namespace ShrincsGolfCandidate.S2795.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- What the layers from `l` on write. -/
def wL (p : HTPos) (l F : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1070 + 8 * l, 0x1090), (0x10a0 + 16 * l, 0x10e0), (0x1260, 0x1310), (0x1360, 0x1378), (0x1600, 0x1780),
    (slotA (1 + htChainOff l), slotA 133), (mnodeA (singleOff p l), mnodeA 6), (mnodeA (dblOff l), mnodeA 37),
    (0x4000, 0x40a0), (0x4100, 0x4428), (0x100000, 0x110000), (F - 272, F), (F + 104, F + 160)]

/-- Bounds for the last `n` layers: steps, cycles, blocks. -/
def stR : Nat → Nat | 0 => 0 | 1 => htMaxCtr 3 * 48 + 300000 | n + 2 => htMaxCtr (2 - n) * 48 + 62300000 + stR (n + 1)
def cyR : Nat → Nat | 0 => 0 | 1 => htMaxCtr 3 * 62 + 300000 | n + 2 => htMaxCtr (2 - n) * 62 + 60300000 + cyR (n + 1)
def blR : Nat → Nat | 0 => 0 | 1 => htMaxCtr 3 + 1000 | n + 2 => htMaxCtr (2 - n) + 1002000 + blR (n + 1)

theorem layer_run {seed : BitVec 128} {lv3 : List (List Node)} {gd : GoodDigest} {msg : Node × Node} {F l n : Nat} {s : MachineState} (hF : Fr F) (hn : l + (n + 1) = 4) (hpc : s.pc = hsP 21)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (henv : Env s seed lv3 gd) (hfm : FM s F msg) :
    ∃ a b c, a + stR n = stR (n + 1) ∧ b + cyR n = cyR (n + 1) ∧ c + blR n = blR (n + 1) ∧ SimRun signImage s (signLayerM seed lv3 gd.pos l msg) a (LPost s gd.pos l F b c) := by
  rcases n with _ | n
  · obtain rfl : l = 3 := by omega
    exact ⟨_, _, _, rfl, rfl, rfl, top_run hF hpc h2 h20 henv hfm⟩
  · obtain rfl : l = 2 - n := by omega
    exact ⟨_, _, _, rfl, rfl, rfl, low_run hF (by omega) hpc h2 h20 henv hfm⟩

abbrev oD : LayerOut := ⟨0, 0, [], [], (0, 0)⟩

theorem lim_frame {s t : MachineState} {p : HTPos} {l F : Nat} {o : LayerOut} (hF : Fr F) (hl : l < 4) (h : LayerInMem s p l o) (hm : MemEqOutside (wL p (l + 1) F) s t) : LayerInMem t p l o := by
  have hlo := hF.lo
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := off_nums hl
  obtain ⟨_, _, hu, hus, hso, hso6, _⟩ := pos_nums p hl
  have hs : mnodeA (singleOff p (l + 1)) ≤ 0x3160 ∧ 0x30a0 ≤ mnodeA (singleOff p l) ∧ mnodeA (singleOff p (l + 1)) = mnodeA (singleOff p l) + 32 * singleLen p l ∧ mnodeA 6 = 0x3160 := by
    unfold mnodeA; omega
  have e133 : slotA 133 = 0x30a0 := rfl
  have e37 : mnodeA 37 = 0x3540 := rfl
  unfold wL at hm
  refine ⟨?_, w2_frame hl hm h.rem (by rng; omega), fun c hc => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [← h.ctr, ctr_addr]; exact fr hm (by omega) (by rng; omega)
  · have e : slotA (1 + htChainOff l + c) = slotA (1 + htChainOff l) + 32 * c := by unfold slotA; ring
    exact node_frame hm (h.chains c hc) (by omega) (by rng; omega)
  · have e : mnodeA (singleOff p l + j) = mnodeA (singleOff p l) + 32 * j := by unfold mnodeA; ring
    exact node_frame hm (h.single j hj) (by omega) (by rng; omega)
  · have e : mnodeA (dblOff l + j) = mnodeA (dblOff l) + 32 * j := by unfold mnodeA; ring
    exact node_frame hm (h.double j hj) (by omega) (by rng; omega)

theorem wl_wL {p : HTPos} {l F : Nat} (hl : l < 4) (a : Word) (ha : ∀ rng ∈ wL p l F, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) :
    (∀ rng ∈ wl p l F, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) ∧ ∀ rng ∈ wL p (l + 1) F, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := off_nums hl
  obtain ⟨_, _, hu, hus, hso, hso6, _⟩ := pos_nums p hl
  have hs : mnodeA (singleOff p (l + 1)) ≤ 0x3160 ∧ mnodeA (singleOff p (l + 1)) = mnodeA (singleOff p l) + 32 * singleLen p l ∧ mnodeA 6 = 0x3160 := by unfold mnodeA; omega
  have e133 : slotA 133 = 0x30a0 := rfl
  have e37 : mnodeA 37 = 0x3540 := rfl
  unfold wL at ha ⊢
  unfold wl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢
  omega

def AllPost (s : MachineState) (p : HTPos) (l F n : Nat) (t : MachineState) (r : Nat ⊕ List LayerOut) (c : ExecCost) : Prop :=
  RegsPreserved allClob s t ∧ MemEqOutside (wL p l F) s t ∧ Cost c (cyR n) (blR n) ∧
  match r with
  | .inl k => k < 4 ∧ t.pc = hsP 218 ∧ t.getReg .x10 = BitVec.ofNat 64 k
  | .inr os => t.pc = hsP 217 ∧ os.length = n ∧ ∀ j < n, LayerInMem t p (l + j) (os.getD j oD)

theorem layers_run {seed : BitVec 128} {lv3 : List (List Node)} {gd : GoodDigest} {F : Nat} (hF : Fr F) : ∀ (n l : Nat) (msg : Node × Node) (s : MachineState), l + n = 4 →
    s.pc = (if l < 4 then hsP 21 else hsP 217) → s.getReg .x2 = BitVec.ofNat 64 F → s.getReg .x20 = BitVec.ofNat 64 l → Env s seed lv3 gd → (l < 4 → FM s F msg) →
    SimRun signImage s (signLayersM seed lv3 gd.pos n l msg) (stR n) (AllPost s gd.pos l F n) := by
  intro n
  induction n with
  | zero =>
    intro l msg s hn hpc _ _ _ _
    rw [if_neg (by omega)] at hpc
    exact sdone (Steps.refl _) ⟨fun _ _ => rfl, fun _ _ => rfl, cost_st 0 0, hpc, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩ le_rfl
  | succ n ih =>
    intro l msg s hn hpc h2 h20 henv hfm
    have hl : l < 4 := by omega
    rw [if_pos hl] at hpc
    obtain ⟨a, b, c, ea, eb, ec, hr⟩ := layer_run (n := n) hF hn hpc h2 h20 henv (hfm hl)
    rw [signLayersM]
    refine sbind hr ?_ ea.le
    rintro t res c1 ⟨r1, m1, hres, k1⟩
    have m1' : MemEqOutside (wL gd.pos l F) s t := m1.mono fun a ha => (wl_wL hl a ha).1
    cases res with
    | none =>
      refine sdone (Steps.refl _) ⟨r1, m1', cost_mono (cost_add k1 (cost_st 0 0)) ?_ ?_, hl, hres⟩ (Nat.zero_le _)
      · rw [← eb]; exact Nat.add_le_add_left (Nat.zero_le _) _
      · rw [← ec]; exact Nat.add_le_add_left (Nat.zero_le _) _
    | some o =>
      obtain ⟨p1, v20, lm, fm⟩ := hres
      have hi := ih (l + 1) o.top t (by omega) p1 ((r1 _ (by decide)).trans h2) v20 (henv.frame m1 (wl_free gd.pos hl hF.lo hF.hi)) (fun h => fm (by omega))
      refine (SimRun.bind_flat (m₂ := 0) hi ?_).conseq le_rfl (fun _ _ _ h _ => h)
      rintro u r c2 ⟨r2, m2, k2, hr2⟩ _
      have R := r1.trans r2 (c := allClob) (fun _ h => h) (fun _ h => h)
      have m2' : MemEqOutside (wL gd.pos l F) t u := m2.mono fun a ha => (wl_wL hl a ha).2
      have K : Cost (c1.add (c2.add ⟨0, 0, 0, 0⟩)) (cyR (n + 1)) (blR (n + 1)) := cost_mono (cost_add k1 (cost_add k2 (cost_st 0 0))) eb.le ec.le
      cases r with
      | inl k => exact sdone (Steps.refl _) ⟨R, m1'.trans m2', K, hr2⟩ le_rfl
      | inr os =>
        obtain ⟨q1, q2, q3⟩ := hr2
        refine sdone (Steps.refl _) ⟨R, m1'.trans m2', K, q1, by rw [List.length_cons, q2], fun j hj => ?_⟩ le_rfl
        rcases j with _ | j
        · exact lim_frame hF hl lm m2
        · have := q3 j (by omega)
          rw [show l + (j + 1) = l + 1 + j by omega]; exact this

theorem sign_run (s : MachineState) (hpc : s.pc = SG_PC_ht_sign) (seed : BitVec 128) (lv3 : List (List Node)) (gd : GoodDigest) (msg : Node × Node)
    (hro : RodataAt s) (hgd : DigestInMem s gd) (hseed : SkSeedInMem s seed) (hlv : HeapAt s ADDR_L3_HEAP 3 lv3)
    (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) (hsp : StackOK s 464) (hhi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (hL : NodeRegs s .x10 .x11 .x12 msg.1) (hR : NodeRegs s .x13 .x14 .x15 msg.2) :
    SimRun signImage s (signLayersM seed lv3 gd.pos 4 0 msg) 510000000 (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1070, 0x1090), (0x10a0, 0x10e0), (0x1260, 0x1310), (0x1360, 0x1378), (0x1600, 0x1780),
        (slotA 47, slotA 133), (mnodeA gd.pos.uLog, mnodeA 37), (0x4000, 0x40a0), (0x4100, 0x4428), (0x100000, 0x110000), stk s 464] ∧
      Cost c 500000000 7600000 ∧
      match r with
      | .inl l => l < 4 ∧ t.getReg .x10 = BitVec.ofNat 64 l
      | .inr os => t.getReg .x10 = -1 ∧ os.length = 4 ∧ ∀ l < 4, LayerInMem t gd.pos l (os.getD l ⟨0, 0, [], [], (0, 0)⟩)) := by
  have hRO : RODATA_LO = 0xfffb20 := rfl
  obtain ⟨sp8, splo, _⟩ := hsp
  obtain ⟨F, hFe⟩ : ∃ F, (s.getReg .x2).toNat = F + 192 := ⟨(s.getReg .x2).toNat - 192, by omega⟩
  have h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 192) := by rw [← hFe, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hF : Fr F := ⟨by omega, by omega, by omega⟩
  have hF24 : F + 192 ≤ 2 ^ 24 := by omega
  have hFlo := hF.lo
  obtain ⟨t1, s1, p1, v2, v20, sv1, fm1, r1, m1⟩ := b0_run hpc hF.f8 hF24 h2 hL hR
  have env1 : Env t1 seed lv3 gd := Env.frame ⟨hro, hgd, hseed, hlv, hdp⟩ m1 (by rng; unfold Free; dsimp only; omega)
  have B : 21 + (stR 4 + 18) ≤ 510000000 ∧ 21 + (cyR 4 + 18) ≤ 500000000 ∧ blR 4 ≤ 7600000 := by decide +kernel
  obtain ⟨_, _, _, u4, u5, _⟩ := pos_nums gd.pos (l := 0) (by decide)
  have e6 : mnodeA 6 = 0x3160 ∧ mnodeA (dblOff 0) = 0x3160 ∧ mnodeA 37 = 0x3540 ∧ slotA (1 + htChainOff 0) = slotA 47 ∧ mnodeA gd.pos.uLog ≤ mnodeA (singleOff gd.pos 0) := by
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩; unfold mnodeA; omega
  have hu6 : mnodeA gd.pos.uLog ≤ 0x3160 := by have := (pos_nums gd.pos (l := 0) (by decide)).2.2.2.2.2.1; unfold mnodeA; omega
  have hrun := layers_run (seed := seed) (lv3 := lv3) (gd := gd) hF 4 0 msg t1 rfl p1 v2 v20 env1 (fun _ => fm1)
  generalize stR 4 = A at *
  refine srun s1 (SimRun.then_steps_var (M := 18) hrun ?_) B.1
  rintro t2 r c ⟨r2, m2, k2, hr⟩ _
  generalize cyR 4 = C at k2 B
  have e133 : slotA 133 = 0x30a0 := rfl
  have x2 : t2.getReg .x2 = BitVec.ofNat 64 F := (r2 _ (by decide)).trans v2
  have sv2 : Sv s t2 F := fun i hi => (fr m2 (by omega) (by unfold wL; rng; omega)).trans (sv1 i hi)
  have R2 : RegsPreserved (.x2 :: allClob) s t2 := r1.trans r2 (by decide) (by decide)
  have M : MemEqOutside [(0x1000, 0x1060), (0x1070, 0x1090), (0x10a0, 0x10e0), (0x1260, 0x1310), (0x1360, 0x1378), (0x1600, 0x1780),
      (slotA 47, slotA 133), (mnodeA gd.pos.uLog, mnodeA 37), (0x4000, 0x40a0), (0x4100, 0x4428), (0x100000, 0x110000), stk s 464] s t2 := fun a ha => by
    simp only [stk, hFe, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m2 a (by unfold wL; rng; omega), m1 a (by rng; omega)]
  cases r with
  | inl k =>
    obtain ⟨hk, p2, v10⟩ := hr
    obtain ⟨u, su, pu, w10, ru, mu⟩ := exit_run p2 hF.f8 hF24 h2 x2 sv2 R2
    exact ⟨17, 17, u, by decide, su, ⟨pu, ru, fun a ha => (mu a).trans (M a ha)⟩, cost_mono (cost_pre (cost_add k2 (cost_st 17 17))) (le_trans (by omega) B.2.1) B.2.2, hk, w10.trans v10⟩
  | inr os =>
    obtain ⟨p2, hlen, hlm⟩ := hr
    obtain ⟨t3, s3, p3, v10, r3, m3⟩ := b19_run p2
    obtain ⟨u, su, pu, w10, ru, mu⟩ := exit_run p3 hF.f8 hF24 h2 ((r3 _ (by decide)).trans x2) (fun i hi => (m3 _).trans (sv2 i hi)) (R2.trans r3 (fun _ h => h) (by decide))
    have Mu : ∀ a, u.getMem a = t2.getMem a := fun a => (mu a).trans (m3 a)
    refine ⟨1 + 17, 1 + 17, u, by decide, s3.trans su, ⟨pu, ru, fun a ha => (Mu a).trans (M a ha)⟩, cost_mono (cost_pre (cost_add k2 (cost_st _ _))) (le_trans (by omega) B.2.1) B.2.2, w10.trans v10, hlen,
      fun l hl => lim_frame hF hl (by have := hlm l hl; rwa [Nat.zero_add] at this) (fun a _ => Mu a)⟩

end ShrincsGolfCandidate.S2795.Machine.HtS
