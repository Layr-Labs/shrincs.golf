import ShrincsGolfCandidate.S2795.Machine.HtSignParts
import ShrincsGolfCandidate.S2795.Machine.HtSignSearch

/-! # Lane S3: one layer of `ht_sign` -/

namespace ShrincsGolfCandidate.S2795.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

theorem sbind {image : Image} {s : MachineState} {α β : Type} {f : OracleComp HashSpec α} {g : α → OracleComp HashSpec β} {m₁ m₂ m : Nat} {P : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop} (h₁ : SimRun image s f m₁ P) (h₂ : ∀ t a c₁, P t a c₁ → SimRun image t (g a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) (hm : m₁ + m₂ ≤ m) :
    SimRun image s (f >>= g) m Q := (SimRun.bind_flat h₁ fun t a c h _ => h₂ t a c h).conseq hm fun _ _ _ h _ => h

/-- End of a layer. -/
def LRes (p : HTPos) (l F : Nat) (t : MachineState) : Option LayerOut → Prop
  | none => t.pc = hsP 218 ∧ t.getReg .x10 = BitVec.ofNat 64 l
  | some o => t.pc = (if l + 1 < 4 then hsP 21 else hsP 217) ∧ t.getReg .x20 = BitVec.ofNat 64 (l + 1) ∧ LayerInMem t p l o ∧ (l < 3 → FM t F o.top)

def LPost (s : MachineState) (p : HTPos) (l F K B : Nat) (t : MachineState) (res : Option LayerOut) (c : ExecCost) : Prop :=
  RegsPreserved allClob s t ∧ MemEqOutside (wl p l F) s t ∧ LRes p l F t res ∧ Cost c K B

section
variable {seed : BitVec 128} {lv3 : List (List Node)} {gd : GoodDigest} {msg : Node × Node} {F l H : Nat}

/-- Counter, remainder and chains of the layer. -/
structure Got (t : MachineState) (l ctr rem : Nat) (ch : List Node) : Prop where
  ctr : t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 ctr
  rem : W2At t (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) rem
  chains : ∀ c < htL l, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) (ch.getD c 0)

theorem w2_frame {rs : List (Nat × Nat)} {s t : MachineState} {x : Nat} (hl : l < 4) (hm : MemEqOutside rs s t) (h : W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) x)
    (hr : ∀ rng ∈ rs, rng.2 ≤ 0x10a0 + 16 * l ∨ 0x10a0 + 16 * l + 16 ≤ rng.1) : W2At t (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) x := by
  have e16 : ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1)) = BitVec.ofNat 64 (0x10a0 + 16 * l) := by
    rw [show ADDR_CARRY = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add]; congr 1; omega
  unfold W2At at h ⊢
  rw [e16, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add] at h ⊢
  exact ⟨(fr hm (by omega) fun r h => by have := hr r h; omega).trans h.1, (fr hm (by omega) fun r h => by have := hr r h; omega).trans h.2⟩

theorem ctr_addr : ADDR_CTRS + BitVec.ofNat 64 (8 * l) = BitVec.ofNat 64 (0x1070 + 8 * l) := by
  rw [show ADDR_CTRS = BitVec.ofNat 64 0x1070 from rfl, bv_ofNat_add]

theorem finish_run {s t : MachineState} {lv : List (List Node)} {ctr rem : Nat} {ch : List Node} (hF : Fr F) (hl : l < 4) (hH8 : H % 8 = 0) (hHlo : 0x50000 ≤ H) (hH : H ≤ 0x100000)
    (h : ST s t seed lv3 gd msg F l H) (hpc : t.pc = hsP 182) (hh : HeapAt t (BitVec.ofNat 64 H) l lv) (g : Got t l ctr rem ch) :
    ∃ u k, k ≤ 153 ∧ Steps signImage t k k u ∧ RegsPreserved allClob s u ∧ MemEqOutside (wl gd.pos l F) s u ∧ u.pc = (if l + 1 < 4 then hsP 21 else hsP 217) ∧
      u.getReg .x20 = BitVec.ofNat 64 (l + 1) ∧ (∀ top, LayerInMem u gd.pos l ⟨ctr, rem, ch, authPath lv l (gd.pos.leafAt l), top⟩) ∧ FM u F msg := by
  have hR : RODATA_LO = 0xfffb20 := rfl
  have hhi := hF.hi
  have hlo := hF.lo
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := off_nums hl
  obtain ⟨_, _, hu, hus, hso, hso6, _⟩ := pos_nums gd.pos hl
  have hm1 : mnodeA (singleOff gd.pos (l + 1)) ≤ 0x3160 ∧ 0x30a0 ≤ mnodeA (singleOff gd.pos l) := by unfold mnodeA; omega
  obtain ⟨t1, k, hk, s1, p1, sg, db, r1, m1⟩ := path_run hl hH8 hHlo hH hpc h.lr (h.mt hl) h.env.gd hh
  obtain ⟨t2, s2, p2, v20, r2, m2⟩ := b18_run p1 hl ((r1 _ (by decide)).trans h.lr.x20)
  have m2' : MemEqOutside [] t1 t2 := fun a _ => m2 a
  have M : MemEqOutside [(mnodeA (singleOff gd.pos l), mnodeA (singleOff gd.pos (l + 1))), (mnodeA (dblOff l), mnodeA (dblOff (l + 1)))] t t2 := fun a ha => (m2 a).trans (m1 a ha)
  refine ⟨t2, k + 3, by omega, s1.trans s2, (h.regs.trans r1 (c := allClob) (fun _ h => h) (by decide)).trans r2 (fun _ h => h) (by decide), h.mem.trans (M.mono ?_), p2, v20, fun top => ⟨?_, ?_, ?_, ?_, ?_⟩,
    h.fm.frame M (by omega) (by rng; omega)⟩
  · intro a ha; rw [wl] at ha; rngat ha; omega
  · rw [← g.ctr, ctr_addr]; exact fr M (by omega) (by rng; omega)
  · exact w2_frame hl M g.rem (by rng; omega)
  · intro c hc
    have e : slotA (1 + htChainOff l + c) = slotA (1 + htChainOff l) + 32 * c := by unfold slotA; ring
    exact node_frame M (g.chains c hc) (by omega) (by rng; omega)
  · intro j hj
    have e : mnodeA (singleOff gd.pos l + j) < 2 ^ 20 := by unfold mnodeA; omega
    exact node_frame m2' (sg j hj) (by omega) (by simp)
  · intro j hj
    have e : mnodeA (dblOff l + j) = mnodeA (dblOff l) + 32 * j := by unfold mnodeA; ring
    exact node_frame m2' (db j hj) (by omega) (by simp)

/-- Search and store of the counter. -/
def FPost (s t : MachineState) (seed : BitVec 128) (lv3 : List (List Node)) (gd : GoodDigest) (msg : Node × Node) (F l H K B : Nat) (u : MachineState) (res : Option (Nat × List Nat)) (c : ExecCost) : Prop :=
  ST s u seed lv3 gd msg F l H ∧ MemEqOutside ((0x1070 + 8 * l, 0x1070 + 8 * l + 8) :: gR (BitVec.ofNat 64 F)) t u ∧ Cost c K B ∧
  match res with
  | none => u.pc = hsP 218 ∧ u.getReg .x10 = BitVec.ofNat 64 l
  | some (ctr, ds) => u.pc = (if l = 3 then hsP 178 else hsP 158) ∧ u.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 ctr ∧ WDigs u ds (htL l) ∧ WotsOK l ds

theorem found_run {s t : MachineState} {tgt : Nat} (hF : Fr F) (hl : l < 4) (htg : tgt < 2 ^ 64) (h : ST s t seed lv3 gd msg F l H) (hpc : t.pc = hsP 107)
    (g : GI t l (htTree l gd.pos.nat) (gd.pos.leafAt l) tgt msg.1 msg.2 (BitVec.ofNat 64 F) (BitVec.ofNat 64 (RODATA_LO + 128 * l))) (h18 : t.getReg .x18 = 0#64) (h26 : t.getReg .x26 = 13#64) :
    SimRun signImage t (srch l (htTree l gd.pos.nat) (gd.pos.leafAt l) tgt msg.1 msg.2 (htMaxCtr l) 0 SKIP_K) (htMaxCtr l * 48 + 191307)
      (FPost s t seed lv3 gd msg F l H (htMaxCtr l * 62 + 191307) (htMaxCtr l)) := by
  have hR : RODATA_LO = 0xfffb20 := rfl
  have hhi := hF.hi
  have hlo := hF.lo
  have hf8 := hF.f8
  obtain ⟨_, _, _, _, w5, w6⟩ := wl_pre (gd := gd) hF hl
  have hlf : gd.pos.leafAt l < 1024 := lt_of_lt_of_le (pos_nums gd.pos hl).1 (by interval_cases l <;> decide)
  have eF : (BitVec.ofNat 64 F).toNat = F := bv_ofNat_toNat_of_lt (by omega)
  have geo : Geo l (BitVec.ofNat 64 F) (BitVec.ofNat 64 (RODATA_LO + 128 * l)) := ⟨hl, bv_ofNat_toNat_of_lt (by omega), by rw [eF]; exact hf8, by rw [eF]; omega, by rw [eF]; omega⟩
  refine (SimRun.then_steps_var (M := 7) (search_run geo hlf htg t hpc g h18 h26) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro u res c ⟨r1, m1, gr, hc⟩ _
  have h1 := h.mono hF hl (r1.mono (by decide)) m1 w5 (by unfold gR; rng; omega)
  cases res with
  | none => exact ⟨0, 0, u, by decide, Steps.refl _, h1, m1.mono fun a ha rng hr => ha rng (List.mem_cons_of_mem _ hr), cost_mono (cost_add hc (cost_st 0 0)) (by omega) le_rfl, gr⟩
  | some x =>
    obtain ⟨ctr, ds⟩ := x
    obtain ⟨pu, _, v18, wd, ok⟩ := gr
    obtain ⟨t2, s2, p2, c2, r2, m2⟩ := b9_run pu hl h1.lr.x20
    have hL : htL l ≤ 22 := by interval_cases l <;> decide
    refine ⟨7, 7, t2, le_rfl, s2, h1.mono hF hl (r2.mono (by decide)) m2 w6 (by rng; omega), fun a ha => ?_, cost_mono (cost_add hc (cost_st 7 7)) (by omega) le_rfl, p2, ?_,
      wdigs_frame m2 wd hL (by rng; omega), ok⟩
    · rw [m2 a (fun r hr => ha r (by simp only [List.mem_singleton] at hr; rw [hr]; exact List.mem_cons_self)), m1 a fun r hr => ha r (List.mem_cons_of_mem _ hr)]
    · rw [ctr_addr, c2, v18]

end
end ShrincsGolfCandidate.S2795.Machine.HtS
