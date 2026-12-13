import ShrincsGolfCandidate.Match.Machine.SparseAt
import ShrincsGolfCandidate.Match.Machine.HtSignTools
import ShrincsGolfCandidate.Match.Machine.FtsOwner1
import ShrincsGolfCandidate.Match.Machine.SgTreeHyb
namespace ShrincsGolfCandidate.S2769.Machine.SparsePad
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgTreeHyb

open SparseAt (addr)
variable {s u v : MachineState} {lf i F k : Nat}
abbrev W (n : Nat) := BitVec.ofNat 64 n
abbrev pc (n : Nat) := SG_PC_open_pad + W (4*n)
abbrev cut (i n : Nat) := (CODE_open_pad.drop i).take n

theorem block {i n : Nat} {r : Result} (b : symRun {} (cut i n) (pc i) 60 = some r)
    (len : i + n ≤ CODE_open_pad.length) (hp : s.pc = pc i) (h : r.obligsSafe s)
    (hcs : symRunConstSafe {} (cut i n) (pc i) 60 SymState.init = true := by decide)
    (hcold : coldRangeBool (pc i) (cut i n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound b (CodeAt.sub codeAt_SG_open_pad i n len) s hp h hcs hcold

shrincs_block saveB := symRun {} (cut 14 3) (pc 14) 60
shrincs_block checkB := symRun {} (cut 17 2) (pc 17) 60
shrincs_block loadB := symRun {} (cut 19 7) (pc 19) 60
shrincs_block clipB := symRun {} (cut 26 1) (pc 26) 60
shrincs_block nextB := symRun {} (cut 27 2) (pc 27) 60
shrincs_block jumpB := symRun {} (cut 30 1) (pc 30) 60
shrincs_block popB := symRun {} (cut 31 4) (pc 31) 60
shrincs_block startB := symRun {} (cut 6 8) (pc 6) 60
shrincs_block pushB := symRun {} (cut 3 3) (pc 3) 60
shrincs_block entryB := symRun {} (cut 0 2) (pc 0) 60

theorem saveRun {a : Nat} {x : Node} (hi : a + 24 ≤ VM_LO) (al : a % 8 = 0)
    (hp : s.pc = pc 14) (h19 : s.getReg .x19 = W a) (h : NodeRegs s .x10 .x11 .x12 x) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = pc 17 ∧ Nd t a x ∧ Fr [] [(a,a+24)] s t := by
  have hvl : VM_LO = 0xfd0000 := rfl
  have hm := store3 (s := s) (t := saveB.res.toState s) (a := a) (nd := x) (fun _ => rfl)
    (by omega) (by ev [h19,W,bv_ofNat_add,Nat.add_zero]) (by ev [h19,W,bv_ofNat_add])
    (by ev [h19,W,bv_ofNat_add]) h.1 h.2.1 h.2.2
  refine ⟨_,block saveB (by decide) hp ?_,rfl,hm.1,SymState.regsPreserved rfl _ _,hm.2⟩
  simp only [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe]; ev [saveB.res,h19,W,bv_ofNat_add]
  refine ⟨?_,?_,?_⟩ <;> exact av8_lo (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

theorem checkRun {j : Nat} (hj : j ≤ 42) (hp : s.pc = pc 17) (h25 : s.getReg .x25 = W j) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = (if j = 42 then pc 31 else pc 19) ∧
      t.getReg .x5 = 42#64 ∧ Fr [.x5] [] s t := by
  refine ⟨_,block checkB (by decide) hp trivial,?_,rfl,frR rfl rfl _⟩
  ev [checkB.res,h25,W]
  interval_cases j <;> decide

theorem loadRun {j : Nat} (hj : j < 42) (hlo : VM_HI ≤ F) (hm : F + 128 ≤ 2^24) (ha : F % 8 = 0)
    (hp : s.pc = pc 19) (sp : s.getReg .x2 = W F) (h5 : s.getReg .x5 = 42#64)
    (h25 : s.getReg .x25 = W j) :
    ∃ t, ColdSteps s 7 7 t ∧ t.pc = (if 42-j < 8 then pc 27 else pc 26) ∧
      t.getReg .x13 = s.getMem (W (F+112)) ∧ t.getReg .x14 = 0#64 ∧
      t.getReg .x15 = W j ∧ t.getReg .x16 = W (42-j) ∧ t.getReg .x17 = 0#64 ∧
      Fr [.x6,.x13,.x14,.x15,.x16,.x17] [] s t := by
  refine ⟨_,block loadB (by decide) hp ?_,?_,?_,rfl,?_,?_,rfl,frR rfl rfl _⟩
  · simp only [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe]; ev [loadB.res,sp,W,bv_ofNat_add]
    exact av8_hi (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
  · ev [loadB.res,h5,h25,W]; interval_cases j <;> decide
  · ev [loadB.res,sp,W,bv_ofNat_add]
  · ev [loadB.res,h25,BitVec.add_zero]
  · ev [loadB.res,h5,h25,W]; apply BitVec.eq_of_toNat_eq; simp; omega

theorem clipRun {j : Nat} (hp : s.pc = (if j < 8 then pc 27 else pc 26))
    (h16 : s.getReg .x16 = W j) :
    ∃ t n, n ≤ 1 ∧ ColdSteps s n n t ∧ t.pc = pc 27 ∧ t.getReg .x16 = W (min 8 j) ∧ Fr [.x16] [] s t := by
  split_ifs at hp with h
  · exact ⟨s,0,by decide,PSteps.refl _,hp,by rwa [Nat.min_eq_right (by omega)],Fr.refl ..⟩
  · exact ⟨_,1,le_rfl,block clipB (by decide) hp trivial,rfl,by rw [Nat.min_eq_left (by omega)]; rfl,frR rfl rfl _⟩

theorem nextRun {a j n : Nat} (hp : s.pc = pc 27) (h19 : s.getReg .x19 = W a)
    (h25 : s.getReg .x25 = W j) (h16 : s.getReg .x16 = W n) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = pc 29 ∧ t.getReg .x19 = W (a + 32) ∧
      t.getReg .x25 = W (j+n) ∧ Fr [.x19,.x25] [] s t := by
  refine ⟨_,block nextB (by decide) hp trivial,rfl,?_,?_,frR rfl rfl _⟩ <;>
    ev [nextB.res,h19,h25,h16,W,bv_ofNat_add]

theorem jumpRun (hp : s.pc = pc 30) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = pc 14 ∧ Fr [] [] s t :=
  ⟨_,block jumpB (by decide) hp trivial,rfl,frR rfl rfl _⟩

theorem popRun (hp : s.pc = pc 31) (hlo : VM_HI ≤ F) (hm : F + 128 ≤ 2^24) (ha : F % 8 = 0) (sp : s.getReg .x2 = W F) :
    ∃ t, ColdSteps s 4 4 t ∧ t.pc = s.getMem (W (F+104)) &&& ~~~1#64 ∧
      t.getReg .x19 = 0#64 ∧ t.getReg .x25 = s.getMem (W (F+120)) ∧ Fr [.x1,.x19,.x25] [] s t := by
  refine ⟨_,block popB (by decide) hp ?_,?_,rfl,?_,frR rfl rfl _⟩
  · simp only [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe]; ev [popB.res,sp,W,bv_ofNat_add]
    refine ⟨?_,?_⟩ <;> exact av8_hi (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
  all_goals ev [popB.res,sp,W,bv_ofNat_add,BitVec.add_zero] <;> rfl

theorem startRun (_hl : lf < htN 3) (_hi : i < htL 3) (hp : s.pc = pc 6)
    (h18 : s.getReg .x18 = W lf) (h27 : s.getReg .x27 = W i) :
    ∃ t, ColdSteps s 8 14 t ∧ t.pc = pc 14 ∧ t.getReg .x19 = W (addr lf i 0) ∧
      t.getReg .x25 = 0#64 ∧ Fr [.x5,.x6,.x19,.x25] [] s t := by
  refine ⟨_,block startB (by decide) hp trivial,rfl,?_,rfl,frR rfl rfl _⟩
  ev [startB.res,h18,h27,W,addr,bv_ofNat_mul,bv_ofNat_add]
  congr 1
  omega

theorem pushRun (hp : s.pc = pc 3) (hlo : VM_HI ≤ F) (hm : F + 128 ≤ 2^24) (ha : F % 8 = 0) (sp : s.getReg .x2 = W F) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = pc 6 ∧
      t.getMem (W (F+104)) = s.getReg .x1 ∧ t.getMem (W (F+112)) = s.getReg .x13 ∧
      t.getMem (W (F+120)) = s.getReg .x25 ∧ Fr [] [(F+104,F+128)] s t := by
  have q : ∀ i j : Nat, i < 128 → j < 128 → i ≠ j → W (F+i) ≠ W (F+j) :=
    fun i j hi hj h => by rw [ne_eq,W,W,ofNat_inj (by omega) (by omega)]; omega
  refine ⟨_,block pushB (by decide) hp ?_,rfl,?_,?_,?_,SymState.regsPreserved rfl _ _,?_⟩
  · simp only [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe]; ev [pushB.res,sp,W,bv_ofNat_add]
    refine ⟨?_,?_,?_⟩ <;> exact av8_hi (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
  · unfold W at q sp
    simp only [W,Result.toState_getMem,pushB.res,memEval,Addr.eval,E.eval,sp,bv_ofNat_add]
    simp [q]
  · unfold W at q sp
    simp only [W,Result.toState_getMem,pushB.res,memEval,Addr.eval,E.eval,sp,bv_ofNat_add]
    simp [q]
  · simp only [W,Result.toState_getMem,pushB.res,memEval,Addr.eval,E.eval,sp,bv_ofNat_add,if_true]
  · apply SymState.memEqOutside s _
    intro kv hkv y hy
    simp only [pushB.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
    have := hy _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl <;> rintro rfl <;>
      simp only [Addr.eval,E.eval,sp,W,bv_ofNat_add,BitVec.toNat_ofNat] at this <;> omega

theorem entryRun (hp : s.pc = SG_PC_ht_leaf + 0x114#64) (h8 : s.getReg .x8 = 3#64) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = pc 3 ∧ t.getReg .x1 &&& ~~~1#64 = SG_PC_ht_leaf + 0x118#64 ∧
      Fr [.x1,.x5] [] s t := by
  obtain ⟨u,a,p,r,g,m⟩ := call_step_cold SparseAt.calls.1 (sgLeaf_cold 69 (by decide)) s hp
  have u8 := (g .x8 (by decide)).trans h8
  have b := block entryB (by decide) (show u.pc = pc 0 from p) trivial
  have f : Fr [.x5] [] u (entryB.res.toState u) := frR rfl rfl _
  refine ⟨_,a.trans b,?_,?_,g.trans f.1 (by decide) (by decide),fun z _ => m z⟩
  · ev [entryB.res,u8]; decide
  · rw [f.1 .x1 (by decide),r]; rfl

end ShrincsGolfCandidate.S2769.Machine.SparsePad
