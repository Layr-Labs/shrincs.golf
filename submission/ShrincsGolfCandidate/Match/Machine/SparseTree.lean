import ShrincsGolfCandidate.Match.Machine.SparseAt
import ShrincsGolfCandidate.Match.Machine.HtSignTools
import ShrincsGolfCandidate.Match.Machine.FtsOwner1
import ShrincsGolfCandidate.Match.Machine.SgCache
import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.SrAll

set_option Elab.async false

section FoldSparsePad
namespace ShrincsGolfCandidate.S2769.Machine.SparsePad
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2795.Machine

open SparseAt (addr)
variable {s u v : MachineState} {lf i F k : Nat}
abbrev W (n : Nat) := BitVec.ofNat 64 n
abbrev pc (n : Nat) := SG_PC_open_pad + W (4*n)
abbrev cut (i n : Nat) := (CODE_open_pad.drop i).take n

theorem block {i n : Nat} {r : Result} (b : symRun {} (cut i n) (pc i) 60 = some r)
    (len : i + n ≤ 30) (hp : s.pc = pc i) (h : r.obligsSafe s)
    (hcs : symRunConstSafe {} (cut i n) (pc i) 60 SymState.init = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_psteps_sound b (CodeAt.sub codeAt_SG_open_pad i n (by change i + n ≤ 36; omega))
    (fun j hj => by
      have hj' : j < n := by
        have hlen : (cut i n).length = n := by
          rw [cut, List.length_take, List.length_drop, show CODE_open_pad.length = 36 from rfl]; omega
        omega
      have e := openPad_cold_all (i + j) (by omega)
      simpa only [pc, W, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc] using e)
    s hp h hcs

shrincs_block saveB := symRun {} (cut 11 3) (pc 11) 60
shrincs_block checkB := symRun {} (cut 14 1) (pc 14) 60
shrincs_block loadB := symRun {} (cut 15 6) (pc 15) 60
shrincs_block clipB := symRun {} (cut 21 1) (pc 21) 60
shrincs_block nextB := symRun {} (cut 22 2) (pc 22) 60
shrincs_block jumpB := symRun {} (cut 25 1) (pc 25) 60
shrincs_block popB := symRun {} (cut 26 4) (pc 26) 60
shrincs_block startB := symRun {} (cut 4 7) (pc 4) 60
shrincs_block pushB := symRun {} (cut 2 2) (pc 2) 60
shrincs_block entryB := symRun {} (cut 0 2) (pc 0) 60

private theorem savLo {a : Nat} (al : a % 8 = 0) (hi : a + 8 ≤ VM_LO) :
    safeAccessValid (W a) 8 = true :=
  safeAccessValid_of_align8 al (by unfold MEMORY_BYTES; unfold VM_LO at hi; omega) (Or.inl (by unfold VM_LO at hi ⊢; omega))

private theorem savHi {a : Nat} (al : a % 8 = 0) (lo : VM_HI ≤ a) (hi : a + 8 ≤ MEMORY_BYTES) :
    safeAccessValid (W a) 8 = true :=
  safeAccessValid_of_align8 al hi (Or.inr lo)

theorem saveRun {a : Nat} {x : Node} (hi : a + 24 ≤ VM_LO) (al : a % 8 = 0)
    (hp : s.pc = pc 11) (h19 : s.getReg .x19 = W a) (h : NodeRegs s .x10 .x11 .x12 x) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = pc 14 ∧ Nd t a x ∧ Fr [] [(a,a+24)] s t := by
  have hi64 : a + 24 ≤ 2^64 := by unfold VM_LO at hi; omega
  have hm := store3 (s := s) (t := saveB.res.toState s) (a := a) (nd := x) (fun _ => rfl)
    hi64 (by ev [h19,W,bv_ofNat_add,Nat.add_zero]) (by ev [h19,W,bv_ofNat_add])
    (by ev [h19,W,bv_ofNat_add]) h.1 h.2.1 h.2.2
  refine ⟨_,block saveB (by decide) hp ?_,rfl,hm.1,SymState.regsPreserved rfl _ _,hm.2⟩
  simp only [Result.obligsSafe, saveB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
    h19, W, bv_ofNat_add, BitVec.add_zero, Nat.add_zero]
  exact ⟨savLo (by omega) (by omega), savLo (by omega) (by omega), savLo al (by omega)⟩

theorem checkRun {j : Nat} (h21 : s.getReg .x21 = 42#64) (hj : j ≤ 42) (hp : s.pc = pc 14) (hjReg : s.getReg .x20 = W j) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = (if j = 42 then pc 26 else pc 15) ∧
      t.getReg .x21 = 42#64 ∧ Fr [.x5] [] s t := by
  refine ⟨_,block checkB (by decide) hp trivial,?_,h21,frR rfl rfl _⟩
  ev [checkB.res,hjReg,h21,W]
  interval_cases j <;> decide

theorem loadRun {j : Nat} (hj : j < 42) (hj8 : j % 8 = 0) (h8 : s.getReg .x8 = 3#64)
    (lo : VM_HI ≤ F) (hm : F + 128 ≤ 2^24) (ha : F % 8 = 0)
    (hp : s.pc = pc 15) (sp : s.getReg .x2 = W F) (h5 : s.getReg .x21 = 42#64)
    (hjReg : s.getReg .x20 = W j) :
    ∃ t, ColdSteps s 6 6 t ∧ t.pc = (if 42-j < 8 then pc 22 else pc 21) ∧
      t.getReg .x13 = s.getMem (W (F+112)) ∧ t.getReg .x14 = 0#64 ∧
      t.getReg .x15 = W j ∧ t.getReg .x16 = W (42-j) ∧ t.getReg .x17 = 0#64 ∧
      Fr [.x6,.x13,.x14,.x15,.x16,.x17] [] s t := by
  refine ⟨_,block loadB (by decide) hp ?_,?_,?_,rfl,?_,?_,rfl,frR rfl rfl _⟩
  · simp only [Result.obligsSafe, loadB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, sp, W, bv_ofNat_add]
    exact savHi (by omega) (by omega) (by unfold MEMORY_BYTES; omega)
  · ev [loadB.res,h5,hjReg,h8,W]
    rcases (show j = 0 ∨ j = 8 ∨ j = 16 ∨ j = 24 ∨ j = 32 ∨ j = 40 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · ev [loadB.res,sp,W,bv_ofNat_add]
  · ev [loadB.res,hjReg,BitVec.add_zero]
  · ev [loadB.res,h5,hjReg,W]; apply BitVec.eq_of_toNat_eq; simp; omega

theorem clipRun {j : Nat} (hp : s.pc = (if j < 8 then pc 22 else pc 21))
    (h16 : s.getReg .x16 = W j) :
    ∃ t n, n ≤ 1 ∧ ColdSteps s n n t ∧ t.pc = pc 22 ∧ t.getReg .x16 = W (min 8 j) ∧ Fr [.x16] [] s t := by
  split_ifs at hp with h
  · exact ⟨s,0,by decide,PSteps.refl _,hp,by rwa [Nat.min_eq_right (by omega)],Fr.refl ..⟩
  · exact ⟨_,1,le_rfl,block clipB (by decide) hp trivial,rfl,by rw [Nat.min_eq_left (by omega)]; rfl,frR rfl rfl _⟩

theorem nextRun {a j n : Nat} (hp : s.pc = pc 22) (h19 : s.getReg .x19 = W a)
    (hjReg : s.getReg .x20 = W j) (h16 : s.getReg .x16 = W n) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = pc 24 ∧ t.getReg .x19 = W (a + 32) ∧
      t.getReg .x20 = W (j+n) ∧ Fr [.x19,.x20] [] s t := by
  refine ⟨_,block nextB (by decide) hp trivial,rfl,?_,?_,frR rfl rfl _⟩ <;>
    ev [nextB.res,h19,hjReg,h16,W,bv_ofNat_add]

theorem jumpRun (hp : s.pc = pc 25) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = pc 11 ∧ Fr [] [] s t :=
  ⟨_,block jumpB (by decide) hp trivial,rfl,frR rfl rfl _⟩

theorem popRun (hp : s.pc = pc 26) (lo : VM_HI ≤ F) (hm : F + 128 ≤ 2^24) (ha : F % 8 = 0) (sp : s.getReg .x2 = W F) :
    ∃ t, ColdSteps s 4 4 t ∧ t.pc = s.getMem (W (F+104)) &&& ~~~1#64 ∧
      t.getReg .x19 = 0#64 ∧ t.getReg .x20 = 22#64 ∧ Fr [.x1,.x19,.x20] [] s t := by
  refine ⟨_,block popB (by decide) hp ?_,?_,rfl,rfl,frR rfl rfl _⟩
  · simp only [Result.obligsSafe, popB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, sp, W, bv_ofNat_add]
    exact savHi (by omega) (by omega) (by unfold MEMORY_BYTES; omega)
  · ev [popB.res,sp,W,bv_ofNat_add,BitVec.add_zero]; rfl

theorem startRun (_hl : lf < htN 3) (_hi : i < htL 3) (hp : s.pc = pc 4) (h20 : s.getReg .x20 = W 22)
    (h18 : s.getReg .x18 = W lf) (h27 : s.getReg .x27 = W i) :
    ∃ t, ColdSteps s 7 13 t ∧ t.pc = pc 11 ∧ t.getReg .x19 = W (addr lf i 0) ∧
      t.getReg .x20 = 0#64 ∧ Fr [.x5,.x6,.x19,.x20] [] s t := by
  refine ⟨_,block startB (by decide) hp trivial,rfl,?_,rfl,frR rfl rfl _⟩
  ev [startB.res,h18,h20,h27,W,addr,bv_ofNat_mul,bv_ofNat_add]
  congr 1
  omega

theorem pushRun (hp : s.pc = pc 2) (lo : VM_HI ≤ F) (hm : F + 128 ≤ 2^24) (ha : F % 8 = 0) (sp : s.getReg .x2 = W F) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = pc 4 ∧
      t.getMem (W (F+104)) = s.getReg .x1 ∧ t.getMem (W (F+112)) = s.getReg .x13 ∧
      Fr [] [(F+104,F+128)] s t := by
  have q : ∀ i j : Nat, i < 128 → j < 128 → i ≠ j → W (F+i) ≠ W (F+j) :=
    fun i j hi hj h => by rw [ne_eq,W,W,ofNat_inj (by omega) (by omega)]; omega
  refine ⟨_,block pushB (by decide) hp ?_,rfl,?_,?_,SymState.regsPreserved rfl _ _,?_⟩
  · simp only [Result.obligsSafe, pushB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, sp, W, bv_ofNat_add]
    exact ⟨savHi (by omega) (by omega) (by unfold MEMORY_BYTES; omega),
           savHi (by omega) (by omega) (by unfold MEMORY_BYTES; omega)⟩
  · unfold W at q sp
    simp only [W,Result.toState_getMem,pushB.res,memEval,Addr.eval,E.eval,sp,bv_ofNat_add]
    simp [q]
  · simp only [W,Result.toState_getMem,pushB.res,memEval,Addr.eval,E.eval,sp,bv_ofNat_add,if_true]
  · apply SymState.memEqOutside s _
    intro kv hkv y hy
    simp only [pushB.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
    have := hy _ List.mem_cons_self
    rcases hkv with rfl | rfl <;> rintro rfl <;>
      simp only [Addr.eval,E.eval,sp,W,bv_ofNat_add,BitVec.toNat_ofNat] at this <;> omega

theorem entryRun (hp : s.pc = SG_PC_ht_leaf + 0x114#64) (h8 : s.getReg .x8 = 3#64) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = pc 2 ∧ t.getReg .x1 &&& ~~~1#64 = SG_PC_ht_leaf + 0x118#64 ∧
      Fr [.x1,.x5] [] s t := by
  obtain ⟨u,a,p,r,g,m⟩ := TreeT.cold_call_step SparseAt.calls.1 (htLeaf_cold_all 69 (by decide)) s hp
  have u8 := (g .x8 (by decide)).trans h8
  have b := block entryB (by decide) (show u.pc = pc 0 from p) trivial
  have f : Fr [.x5] [] u (entryB.res.toState u) := frR rfl rfl _
  refine ⟨_,a.trans b,?_,?_,g.trans f.1 (by decide) (by decide),fun z _ => m z⟩
  · ev [entryB.res,u8]; decide
  · rw [f.1 .x1 (by decide),r]; decide

end ShrincsGolfCandidate.S2769.Machine.SparsePad
end FoldSparsePad

section FoldSparseCycle
namespace ShrincsGolfCandidate.S2769.Machine.SparsePad
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2795.Machine

open SparseAt (addr)
variable {s u v : MachineState} {lf i F k : Nat}

/-- Hybrid VM `Run` combinator separating host steps `M`, non-oracle cycles `K`, and oracle blocks `B`. -/
abbrev HRun {α : Type} (s : MachineState) (p : OracleComp HashSpec α) (M K B : Nat) (P : MachineState → α → Prop) : Prop :=
  HybRun s p M (fun t a c => P t a ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + K ∧ c.blocks ≤ B)

theorem HRun.mono {α : Type} {p : OracleComp HashSpec α} {M M' K K' B B' : Nat} {P Q : MachineState → α → Prop}
    (h : HRun s p M K B P) (hM : M ≤ M') (hK : K ≤ K') (hB : B ≤ B') (hP : ∀ t a, P t a → Q t a) :
    HRun s p M' K' B' Q :=
  h.conseq hM fun t a c ⟨hp, hc, hb⟩ _ => ⟨hP t a hp, by omega, by omega⟩

theorem HRun.ret {α : Type} {a : α} {P : MachineState → α → Prop} (h : P s a) : HRun s (pure a) 0 0 0 P :=
  (HybRun.ret a).conseq le_rfl fun _ _ _ ⟨h1, h2, h3⟩ _ => by
    subst h1 h2 h3; exact ⟨h, Nat.zero_le _, le_rfl⟩

theorem HRun.cold {α : Type} {p : OracleComp HashSpec α} {P : MachineState → α → Prop} {k cyc M K B : Nat}
    (hs : ColdSteps s k cyc u) (h : HRun u p M K B P) : HRun s p (25 * k + M) (27 * k + K) B P :=
  TreeT.hybPre hs h fun t a c0 c' _ hc0 hbl0 _ ⟨hp, hc, hb⟩ =>
    ⟨hp, by simp only [ExecCost.add, hbl0, Nat.zero_add]; omega, by simp only [ExecCost.add, hbl0, Nat.zero_add]; omega⟩

theorem HRun.bind {α β : Type} {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    {M M' K K' B B' : Nat} {P : MachineState → α → Prop} {Q : MachineState → β → Prop}
    (h : HRun s p M K B P) (h' : ∀ t a, P t a → HRun t (f a) M' K' B' Q) :
    HRun s (p >>= f) (M + M') (K + K') (B + B') Q :=
  (HybRun.bind_flat (m₂ := M') h fun t a c1 ⟨hp, hc1, hb1⟩ _ =>
    (h' t a hp).conseq le_rfl fun u b c2 ⟨hq, hc2, hb2⟩ _ =>
      ⟨hq, by simp only [ExecCost.add, Nat.mul_add]; omega, by simp only [ExecCost.add]; omega⟩)

theorem HRun.andThen {α : Type} {p : OracleComp HashSpec α} {P Q : MachineState → α → Prop} {M K B d : Nat}
    (h : HRun s p M K B P) (h' : ∀ t a, P t a → ∃ u k cyc, k ≤ d ∧ ColdSteps t k cyc u ∧ Q u a) :
    HRun s p (M + 25 * d) (K + 27 * d) B Q := by
  have h2 : HRun s (p >>= pure) (M + 25 * d) (K + 27 * d) (B + 0) Q := HRun.bind h fun t a ha => by
    obtain ⟨u, k, cyc, hk, hs, hq⟩ := h' t a ha
    exact (HRun.cold hs (HRun.ret hq)).mono (by omega) (by omega) le_rfl (fun _ _ x => x)
  rwa [bind_pure] at h2

-- During sparse opening, x20 holds the chain position and x21 stays at 42.
-- The return path restores x20 to the known layer-3 chain count.
abbrev cl := Reg.x19 :: .x20 :: callerClob
abbrev row (lf i : Nat) := (addr lf i 0,addr lf i 0 + 224)
abbrev scratch := [(0x1000,0x1060),(0x3600,0x38d0)]
abbrev changes (F lf i : Nat) := row lf i :: (F+104,F+128) :: scratch
abbrev headWord (lf i : Nat) := packHdr0 0 KIND_F_HT 3 lf i 0 0

structure Context (F lf i : Nat) : Prop where
  align : F % 8 = 0
  lo : VM_HI ≤ F
  hi : F + 128 ≤ 2^24
  leaf : lf < htN 3
  ch : i < htL 3

theorem Context.atSlot (h : Context F lf i) (hk : k < 7) :
    addr lf i k + 24 ≤ VM_LO ∧ addr lf i k % 8 = 0 ∧
    0xde0000 ≤ addr lf i k ∧ addr lf i k + 24 ≤ F := by
  obtain ⟨al,_,hi,_⟩ := SparseAt.bounds h.leaf h.ch hk
  have := h.lo
  unfold addr VM_LO VM_HI at *
  omega

structure Ready (F lf i : Nat) (s : MachineState) (es : List Node) (k j : Nat)
    (xs : List Node) (t : MachineState) (x : Node) : Prop where
  hp : t.pc = pc 11
  sp : t.getReg .x2 = W F
  ra : t.getMem (W (F+104)) &&& ~~~1#64 = SG_PC_ht_leaf + 0x118#64
  hdr : t.getMem (W (F+112)) = headWord lf i
  width : t.getReg .x21 = 42#64
  cursor : t.getReg .x19 = W (addr lf i k)
  height : t.getReg .x20 = W j
  nd : NodeRegs t .x10 .x11 .x12 x
  pre : TreeT.FoldPre t 3 0 i es
  pair : k ≠ 0 → foldA 3 ≤ i → PairBlk t 3 0 es
  fr : Fr cl (changes F lf i) s t
  len : xs.length = k
  slots : ∀ n < k, Nd t (addr lf i n) (xs.getD n 0)

variable {j n : Nat} {xs es : List Node} {x : Node}
theorem writeSlot (h : Context F lf i) (hk : k < 7) (hj : j ≤ 42)
    (I : Ready F lf i s es k j xs u x) :
    ∃ t, ColdSteps u 4 4 t ∧ t.pc = (if j = 42 then pc 26 else pc 15) ∧
      t.getReg .x21 = 42#64 ∧ Fr [.x5] [(addr lf i k,addr lf i k + 24)] u t ∧
      ∀ m < k+1, Nd t (addr lf i m) ((xs ++ [x]).getD m 0) := by
  obtain ⟨hi,al,_,_⟩ := h.atSlot hk
  obtain ⟨v,a,p,nd,f⟩ := saveRun hi al I.hp I.cursor I.nd
  obtain ⟨t,b,q,z,g⟩ := checkRun ((f.1 _ (by decide)).trans I.width) hj p ((f.1 _ (by decide)).trans I.height)
  have w : Fr [.x5] [(addr lf i k,addr lf i k + 24)] u t :=
    (f.weaken (by simp) (FtsOwn.Sub.refl _)).trans (g.weaken (fun _ h => h) (by simp [FtsOwn.Sub]))
  refine ⟨t,a.trans b,q,z,w,fun m hm => ?_⟩
  rw [TreeT.getD_snoc _ _ _ _ (by rw [I.len]; omega),I.len]
  split_ifs with lt
  · have := (h.atSlot (show m < 7 by omega)).1
    exact (I.slots m lt).frame w.2 (by unfold VM_LO at this; omega) (by simp [addr]; omega)
  · obtain rfl : m = k := by omega
    exact nd.frame g.2 (by unfold VM_LO at hi; omega) (by simp)

theorem prepare {a : Nat} (h : Context F lf i) (hj : j < 42) (hj8 : j % 8 = 0) (h8 : u.getReg .x8 = 3#64) (hn : n = min 8 (42-j))
    (p : u.pc = pc 15) (sp : u.getReg .x2 = W F) (z : u.getReg .x21 = 42#64)
    (pos : u.getReg .x19 = W a) (ht : u.getReg .x20 = W j)
    (hdr : u.getMem (W (F+112)) = headWord lf i) (nd : NodeRegs u .x10 .x11 .x12 x) :
    ∃ t d, d ≤ 10 ∧ ColdSteps u d d t ∧ t.pc = pc 24 ∧ t.getReg .x19 = W (a+32) ∧
      t.getReg .x20 = W (j+n) ∧ ChainArgs t 3 0 lf i j n x ∧ Fr cl [] u t := by
  subst n
  obtain ⟨v,b,q,v13,v14,v15,v16,v17,f⟩ := loadRun hj hj8 h8 h.lo h.hi h.align p sp z ht
  obtain ⟨w,d,hd,c,r,w16,g⟩ := clipRun q v16
  have fg : Fr [.x6,.x13,.x14,.x15,.x16,.x17] [] u w :=
    f.trans (g.weaken (by decide) (FtsOwn.Sub.refl _))
  obtain ⟨t,e,y,t19,endReg,l⟩ := nextRun r ((fg.1 _ (by decide)).trans pos) ((fg.1 _ (by decide)).trans ht) w16
  have gl : RegsPreserved [.x16,.x19,.x20] v t := g.1.trans l.1 (by decide) (by decide)
  have all : Fr [.x6,.x13,.x14,.x15,.x16,.x17,.x19,.x20] [] u t :=
    (fg.weaken (by decide) (FtsOwn.Sub.refl _)).trans (l.weaken (by decide) (FtsOwn.Sub.refl _))
  refine ⟨_,_,?_,(b.trans c).trans e,y,t19,endReg,?_,all.weaken (by decide) (FtsOwn.Sub.refl _)⟩
  · omega
  · exact ⟨⟨(all.1 _ (by decide)).trans nd.1,(all.1 _ (by decide)).trans nd.2.1,
      (all.1 _ (by decide)).trans nd.2.2⟩,(gl _ (by decide)).trans (v13.trans hdr),
      (gl _ (by decide)).trans v14,(gl _ (by decide)).trans v15,(l.1 _ (by decide)).trans w16,
      (gl _ (by decide)).trans v17⟩

theorem slotFrame (_h : Context F lf i) (hk : k < 7)
    (f : Fr [.x5] [(addr lf i k,addr lf i k + 24)] u v) : Fr cl (changes F lf i) u v := by
  refine f.weaken (by decide) ?_
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact ⟨row lf i,List.mem_cons_self,by unfold row addr; omega,by unfold row addr; omega⟩

theorem cycle {r a b : Nat} (h : Context F lf i) (hk : k < 6) (hj : j < 42) (hn : n = min 8 (42-j))
    (hj8 : j % 8 = 0) (h8 : s.getReg .x8 = 3#64) (rt : TreeT.Rt 3 i r a b) (I : Ready F lf i s es k j xs u x) :
    HRun u (TreeT.runM 3 0 lf i es j n x) (459 + r + b*n) (491 + r + b*n) n
      (Ready F lf i s es (k+1) (j+n) (xs ++ [x])) := by
  obtain ⟨v,z,p,limit,f,slots⟩ := writeSlot h (by omega) (by omega) I
  rw [if_neg (by omega : j ≠ 42)] at p
  obtain ⟨_,_,minA,maxA⟩ := h.atSlot (show k < 7 by omega)
  have vf : ∀ o, o < 128 → v.getMem (W (F+o)) = u.getMem (W (F+o)) :=
    fun o ho => mem_nat f.2 (by have := h.hi; omega) (by simp; omega)
  obtain ⟨w,d,hd,y,pw,w19,nextReg,args,g⟩ := prepare h hj hj8 ((f.1 _ (by decide)).trans ((I.fr.1 _ (by decide)).trans h8)) hn p ((f.1 _ (by decide)).trans I.sp) limit
    ((f.1 _ (by decide)).trans I.cursor) ((f.1 _ (by decide)).trans I.height)
    ((vf _ (by decide)).trans I.hdr) ⟨(f.1 _ (by decide)).trans I.nd.1,
      (f.1 _ (by decide)).trans I.nd.2.1,(f.1 _ (by decide)).trans I.nd.2.2⟩
  have P := (I.pre.keep (by decide) (f.1 _ (by decide)) f.2 (by simp; omega)).keep
    (by decide) (g.1 _ (by decide)) g.2 (by simp)
  have entry : TreeT.FoldEntry (SG_PC_ht_leaf + 0x106c#64) SG_PC_run_fold w 0 :=
    TreeT.directEntry SparseAt.calls.2 (openPad_cold_all 24 (by decide)) w pw 0
  have run := TreeT.chainCall (off := 0x106c#64) w entry 3 0 lf i j n x es rt
    (by decide) h.ch (by change _ ≤ 42; omega) P args.node args.hdr args.tree args.st args.n args.z
  have hab : a ≤ b := by rcases rt with q|q|q <;> omega
  have step : HRun w (TreeT.runM 3 0 lf i es j n x) (84 + r + b*n) (86 + r + b*n) n (fun t res =>
      t.pc = pc 25 ∧ NodeRegs t .x10 .x11 .x12 res ∧ Fr callerClob scratch w t ∧
      (foldA 3 ≤ i → PairBlk t 3 0 es)) := by
    refine run.conseq (by have := Nat.mul_le_mul_right n hab; omega) ?_
    rintro t res c ⟨pt,nd,fr,mem,pair,cost⟩ _
    exact ⟨⟨by rw [pt]; decide,nd,⟨fr,mem⟩,pair⟩,by have := cost.1; omega,cost.2⟩
  refine (HRun.cold (z.trans y) (HRun.andThen (d := 1) (Q := Ready F lf i s es (k+1) (j+n) (xs ++ [x])) step ?_)).mono
    (by omega) (by omega) le_rfl (fun _ _ h => h)
  rintro t res ⟨pt,nd,l,pair⟩
  obtain ⟨o,jmp,po,m⟩ := jumpRun pt
  have vo : Fr cl scratch v o :=
    ((g.weaken (fun _ h => h) (by simp [FtsOwn.Sub])).trans
      (l.weaken (by decide) (FtsOwn.Sub.refl _))).trans (m.weaken (by simp) (by simp [FtsOwn.Sub]))
  have uf : ∀ off, off < 128 → o.getMem (W (F+off)) = u.getMem (W (F+off)) := by
    intro off hoff
    have := h.lo; unfold VM_HI at this
    exact (mem_nat vo.2 (by have := h.hi; omega) (by simp [scratch]; omega)).trans (vf _ hoff)
  have ends : foldA 3 ≤ i → PairBlk o 3 0 es := fun hi =>
    TreeT.pairKeep (by decide) (pair hi) m.2 (by simp)
  refine ⟨o,1,1,le_rfl,jmp,po,(vo.1 _ (by decide)).trans ((f.1 _ (by decide)).trans I.sp),
    by rw [uf 104 (by decide), I.ra],(uf _ (by decide)).trans I.hdr,(m.1 _ (by decide)).trans ((l.1 _ (by decide)).trans ((g.1 _ (by decide)).trans ((f.1 _ (by decide)).trans I.width))),
    ?_,(m.1 _ (by decide)).trans ((l.1 _ (by decide)).trans nextReg),
    ⟨(m.1 _ (by decide)).trans nd.1,(m.1 _ (by decide)).trans nd.2.1,(m.1 _ (by decide)).trans nd.2.2⟩,
    ?_,fun _ => ends,?_,by simp [I.len],fun o' ho => ?_⟩
  · rw [m.1 _ (by decide),l.1 _ (by decide),w19,show addr lf i k + 32 = addr lf i (k+1) by unfold addr; omega]
  · intro hi
    obtain ⟨len,val⟩ := P hi
    refine ⟨len,?_⟩
    split_ifs at val ⊢
    · exact TreeT.endsKeep (by decide) val ((m.1 _ (by decide)).trans (l.1 _ (by decide)))
        (l.trans (m.weaken (by simp) (by simp [FtsOwn.Sub]))).2 (by decide)
    · exact ends hi
  · refine (I.fr.trans (slotFrame h (by omega) f)).trans (vo.weaken (fun _ h => h) ?_)
    exact fun r hr => ⟨r,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr),le_rfl,le_rfl⟩
  · obtain ⟨a1,_,a2,_⟩ := h.atSlot (show o' < 7 by omega)
    exact (slots o' ho).frame vo.2 (by unfold VM_LO at a1; omega) (by simp [scratch]; omega)

end ShrincsGolfCandidate.S2769.Machine.SparsePad
end FoldSparseCycle


section E1SparseSave
namespace ShrincsGolfCandidate.S2769.Machine.SparsePad
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2795.Machine

open SparseAt (addr)
variable {s u v : MachineState} {lf i F k : Nat}
variable {es : List Node} {x : Node}

theorem enter (h : Context F lf i) (hp : s.pc = SG_PC_ht_leaf + 0x114#64)
    (sp : s.getReg .x2 = W F) (h8 : s.getReg .x8 = 3#64) (h18 : s.getReg .x18 = W lf) (h20 : s.getReg .x20 = W 22) (h21 : s.getReg .x21 = 42#64)
    (h27 : s.getReg .x27 = W i) (h13 : s.getReg .x13 = headWord lf i)
    (nd : NodeRegs s .x10 .x11 .x12 x) (pre : TreeT.FoldPre s 3 0 i es) :
    ∃ t, ColdSteps s 12 18 t ∧ Ready F lf i s es 0 0 [] t x := by
  obtain ⟨v,a,p,ra,f⟩ := entryRun hp h8
  obtain ⟨w,b,q,b1,b2,g⟩ := pushRun p h.lo h.hi h.align ((f.1 _ (by decide)).trans sp)
  have sw : Fr [.x1,.x5] [(F+104,F+128)] s w :=
    (f.weaken (fun _ x => x) (by simp [FtsOwn.Sub])).trans (g.weaken (by simp) (FtsOwn.Sub.refl _))
  obtain ⟨t,c,r,pos,j,l⟩ := startRun h.leaf h.ch q ((sw.1 _ (by decide)).trans h20) ((sw.1 _ (by decide)).trans h18) ((sw.1 _ (by decide)).trans h27)
  have st : Fr [.x1,.x5,.x6,.x19,.x20] [(F+104,F+128)] s t :=
    (sw.weaken (by decide) (FtsOwn.Sub.refl _)).trans (l.weaken (by decide) (by simp [FtsOwn.Sub]))
  refine ⟨t,(a.trans b).trans c,r,(st.1 _ (by decide)).trans sp,?_,?_,?_,pos,j,
    ⟨(st.1 _ (by decide)).trans nd.1,(st.1 _ (by decide)).trans nd.2.1,(st.1 _ (by decide)).trans nd.2.2⟩,
    pre.keep (by decide) (st.1 _ (by decide)) st.2 (by have := h.lo; unfold VM_HI at this; simp; omega),
    fun k => absurd rfl k,st.weaken (by decide) ?_,rfl,fun _ hn => absurd hn (by omega)⟩
  · rw [l.2 _ (by simp),b1,ra]
  · rw [l.2 _ (by simp),b2,f.1 _ (by decide),h13]
  · exact (st.1 _ (by decide)).trans h21
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,le_rfl,le_rfl⟩

structure Done (F lf i : Nat) (s : MachineState) (es : List Node) (t : MachineState) (y : Node × List Node) : Prop where
  hp : t.pc = SG_PC_ht_leaf + 0x118#64
  nd : NodeRegs t .x10 .x11 .x12 y.1
  fr : Fr callerClob (changes F lf i) s t
  slots : ∀ k < 7, Nd t (addr lf i k) (y.2.getD k 0)
  pair : foldA 3 ≤ i → PairBlk t 3 0 es

theorem finish {xs : List Node} (h20 : s.getReg .x20 = W 22) (h : Context F lf i) (zero : s.getReg .x19 = 0#64)
    (I : Ready F lf i s es 6 42 xs u x) :
    HRun u (pure (x,xs ++ [x])) 200 216 0 (Done F lf i s es) := by
  obtain ⟨v,a,p,_,f,slots⟩ := writeSlot h (by decide) (by decide) I
  rw [if_pos rfl] at p
  obtain ⟨t,b,q,z,endReg,g⟩ := popRun p h.lo h.hi h.align ((f.1 _ (by decide)).trans I.sp)
  have fg : Fr [.x1,.x5,.x19,.x20] [(addr lf i 6,addr lf i 6 + 24)] u t :=
    (f.weaken (by decide) (FtsOwn.Sub.refl _)).trans (g.weaken (by decide) (by simp [FtsOwn.Sub]))
  have st := (I.fr.trans (slotFrame h (by decide) f)).trans (g.weaken (by decide) (by simp [FtsOwn.Sub]))
  obtain ⟨_,_,lo,hi⟩ := h.atSlot (show 6 < 7 by decide)
  have keep : ∀ o < 128, v.getMem (W (F+o)) = u.getMem (W (F+o)) := fun o ho =>
    mem_nat f.2 (by have := h.hi; omega) (by simp; omega)
  refine HRun.cold (a.trans b) (HRun.ret ?_)
  refine ⟨by rw [q,keep _ (by decide),I.ra],⟨(fg.1 _ ?_).trans I.nd.1,(fg.1 _ ?_).trans I.nd.2.1,
    (fg.1 _ ?_).trans I.nd.2.2⟩,⟨?_,st.2⟩,fun k hk => ?_,fun hi => ?_⟩
  · decide
  · decide
  · decide
  · intro r hr
    by_cases h19 : r = .x19
    · rw [h19,z,zero]
    by_cases hjReg : r = .x20
    · rw [hjReg,endReg,h20]
    exact st.1 _ (by simp [cl,h19,hjReg,hr])
  · exact (slots k hk).frame g.2 (by have := (h.atSlot hk).1; unfold VM_LO at this; omega) (by simp)
  · exact TreeT.pairKeep (by decide) (I.pair (by decide) hi) fg.2 (by simp; omega)

theorem saveM_run {r a b : Nat} (h : Context F lf i) (hp : s.pc = SG_PC_ht_leaf + 0x114#64)
    (sp : s.getReg .x2 = W F) (h8 : s.getReg .x8 = 3#64) (h18 : s.getReg .x18 = W lf) (h20 : s.getReg .x20 = W 22) (h21 : s.getReg .x21 = 42#64)
    (h19 : s.getReg .x19 = 0#64) (h27 : s.getReg .x27 = W i) (h13 : s.getReg .x13 = headWord lf i)
    (nd : NodeRegs s .x10 .x11 .x12 x) (pre : TreeT.FoldPre s 3 0 i es) (rt : TreeT.Rt 3 i r a b) :
    HRun s (Sparse.saveM (TreeT.runM 3 0 lf i es) x) (3254 + 6*r + b*42) (3486 + 6*r + b*42) 42 (Done F lf i s es) := by
  obtain ⟨t,z,I⟩ := enter h hp sp h8 h18 h20 h21 h27 h13 nd pre
  let ms := 459 + r + b*8
  let ds := 459 + r + b*2
  let mc := 491 + r + b*8
  let dc := 491 + r + b*2
  have eqM : 3254 + 6*r + b*42 = 300 + (ms + (ms + (ms + (ms + (ms + (ds + 200)))))) := by unfold ms ds; omega
  have eqK : 3486 + 6*r + b*42 = 324 + (mc + (mc + (mc + (mc + (mc + (dc + 216)))))) := by unfold mc dc; omega
  rw [eqM, eqK]
  unfold Sparse.saveM
  refine HRun.cold z ?_
  refine HRun.bind (M' := ms + (ms + (ms + (ms + (ds + 200))))) (K' := mc + (mc + (mc + (mc + (dc + 216))))) (B' := 34)
    (cycle (n := 8) h (by decide) (by decide) rfl (by decide) h8 rt I) ?_
  intro t1 x1 I1
  refine HRun.bind (M' := ms + (ms + (ms + (ds + 200)))) (K' := mc + (mc + (mc + (dc + 216)))) (B' := 26)
    (cycle (n := 8) h (by decide) (by decide) rfl (by decide) h8 rt I1) ?_
  intro t2 x2 I2
  refine HRun.bind (M' := ms + (ms + (ds + 200))) (K' := mc + (mc + (dc + 216))) (B' := 18)
    (cycle (n := 8) h (by decide) (by decide) rfl (by decide) h8 rt I2) ?_
  intro t3 x3 I3
  refine HRun.bind (M' := ms + (ds + 200)) (K' := mc + (dc + 216)) (B' := 10)
    (cycle (n := 8) h (by decide) (by decide) rfl (by decide) h8 rt I3) ?_
  intro t4 x4 I4
  refine HRun.bind (M' := ds + 200) (K' := dc + 216) (B' := 2)
    (cycle (n := 8) h (by decide) (by decide) rfl (by decide) h8 rt I4) ?_
  intro t5 x5 I5
  refine HRun.bind (M' := 200) (K' := 216) (B' := 0)
    (cycle (n := 2) h (by decide) (by decide) rfl (by decide) h8 rt I5) ?_
  intro t6 x6 I6
  exact finish h20 h h19 I6

end ShrincsGolfCandidate.S2769.Machine.SparsePad

end E1SparseSave

section E1SparseChain

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (foldChainM pairOf)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

open SparsePad (W Context row)
open FtsOwn (Nd)
set_option maxHeartbeats 1500000

theorem sparseChain {F lf : Nat} {cb : Word} {c : Nat} (cs : List Nat) (es : List Node) {r a b : Nat}
    (hR : Rt 3 c r a b) (s : MachineState) (hpc : s.pc = SG_PC_ht_leaf + 0x68#64)
    (h : LeafRegs s F 3 0 lf 0 cb c) (C : Context F lf c) (hFlo32 : VM_HI + 32 ≤ F) (hcb : CBuf cb)
    (hcs : CoefAt s cb cs) (hP : FoldPre s 3 0 c es) :
    HybRun s (Sparse.saveM (runM 3 0 lf c es) (startOf cs lf c)) (5184 + 6*r + b*42) (fun t y k =>
      t.pc = SG_PC_ht_leaf + 0x118#64 ∧ NodeRegs t .x10 .x11 .x12 y.1 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000,0x1060),(0x3600,0x38d0),row lf c,(F-32,F),(F+104,F+128)] s t ∧
      (∀ j < 7, Nd t (SparseAt.addr lf c j) (y.2.getD j 0)) ∧ (foldA 3 ≤ c → PairBlk t 3 0 es) ∧
      Cost k (6052 + 6*r + b*42) 42) := by
  have hFhi' := C.hi
  have hF8 := C.align
  have hFlo := C.lo; unfold VM_HI at hFlo
  have hlf : lf < 4096 := lt_trans C.leaf (by decide)
  have hc' : c < 22 := C.ch
  have hl : 3 < 4 := by decide
  obtain ⟨s1, a1, p1, r1, m1, v1, w1⟩ := lfA_spec s hpc h hlf hc'
  obtain ⟨s2, a2, p2, ra2, r2, m2⟩ := cold_call_step sg_leaf_c0 (htLeaf_cold_all 33 (by decide)) s1 p1
  have R2 : RegsPreserved callerClob s s2 := r1.trans r2 (fun _ h => h) (by decide)
  have M2 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have sp2 : (s2.getReg .x2).toNat = F := by rw [(h.keep R2).r2, BitVec.toNat_ofNat]; omega
  have hPoly := SgNat.hyb_poly_at s2 p2 (L_MAX * (lf % 12) + c + 1) cb cs (by simp only [L_MAX]; omega) hcb
    (coef_keep (rs := []) (fun a _ => M2 a) hcs hcb (by simp))
    ⟨by rw [sp2]; exact hF8, by rw [sp2]; omega, by rw [sp2]; unfold MEMORY_BYTES; omega⟩
    (by rw [sp2]; exact hFlo32) ((r2 _ (by decide)).trans v1) ((r2 _ (by decide)).trans w1)
  have hPre : HybRun s (pure ()) 1930 (fun s5 _ c0 =>
      s5.pc = SG_PC_ht_leaf + 0x114#64 ∧ RegsPreserved callerClob s s5 ∧
      MemEqOutside [(F - 32, F)] s s5 ∧
      NodeRegs s5 .x10 .x11 .x12 (startOf cs lf c) ∧ s5.getReg .x13 = SparsePad.headWord lf c ∧
      FoldPre s5 3 0 c es ∧ Cost c0 2566 0) := by
    have h1 : HybRun s2 (pure ()) (1480 + 25 * 10) (fun s5 _ c0 =>
        s5.pc = SG_PC_ht_leaf + 0x114#64 ∧ RegsPreserved callerClob s s5 ∧
        MemEqOutside [(F - 32, F)] s s5 ∧
        NodeRegs s5 .x10 .x11 .x12 (startOf cs lf c) ∧ s5.getReg .x13 = SparsePad.headWord lf c ∧
        FoldPre s5 3 0 c es ∧ Cost c0 2350 0) := by
      refine HybRun.then_steps_var27 (M := 10) hPoly fun s3 _ c3 ⟨v3, ⟨p3, r3, m3⟩, hc3⟩ _ => ?_
      have p3' : s3.pc = SG_PC_ht_leaf + 0x88#64 := by rw [p3, ra2]; decide
      have R3 : RegsPreserved callerClob s s3 := R2.trans r3 (fun _ h => h) (fun _ h => h)
      have M3 : MemEqOutside [(F - 32, F)] s s3 := fun a ha => (m3 a (by rw [stk, sp2]; exact ha)).trans (M2 a)
      obtain ⟨s4, a4, p4, r4, m4, v4⟩ := lfB_spec s3 p3' (h.keep R3) hl hlf hc' (by decide)
      have R4 : RegsPreserved callerClob s s4 := R3.trans r4 (fun _ h => h) (by decide)
      have M4 : MemEqOutside [(F - 32, F)] s s4 := fun a ha => (m4 a).trans (M3 a ha)
      have V4 : NodeRegs s4 .x10 .x11 .x12 (startOf cs lf c) :=
        ⟨(r4 _ (by decide)).trans v3.1, (r4 _ (by decide)).trans v3.2.1, (r4 _ (by decide)).trans v3.2.2⟩
      have P4 : FoldPre s4 3 0 c es := hP.keep hl (R4 _ (by decide)) M4 (by simp only [List.forall_mem_singleton]; omega)
      rw [if_pos rfl] at p4
      obtain ⟨s5, a5, p5, r5, m5, _, _, _, _⟩ := lfG_spec s4 p4 (h.keep R4)
      have R5 : RegsPreserved callerClob s s5 := R4.trans r5 (fun _ h => h) (by decide)
      have M5 : MemEqOutside [(F - 32, F)] s s5 := fun a ha => (m5 a).trans (M4 a ha)
      refine ⟨10, 10, s5, le_rfl, a4.trans a5, fun hk hc_4 _ hcy4 =>
        ⟨p5, R5, M5,
         ⟨(r5 _ (by decide)).trans V4.1, (r5 _ (by decide)).trans V4.2.1, (r5 _ (by decide)).trans V4.2.2⟩,
         (r5 _ (by decide)).trans v4,
         P4.keep (rs := []) hl (r5 _ (by decide)) (fun a _ => m5 a) (by simp), ?_⟩⟩
      have h3c := hc3.1; have h3b := hc3.2
      exact ⟨by simp only [ExecCost.add, Nat.add_zero]; omega, by simp only [ExecCost.add, Nat.add_zero]; omega⟩
    refine (hybPre (a1.trans a2) h1 fun s5 _ c0 c' _ hc0 hbl0 _ ⟨q1, q2, q3, q4, q5, q6, q7⟩ => ?_).conseq (by decide) (fun _ _ _ h _ => h)
    have h7c := q7.1; have h7b := q7.2
    exact ⟨q1, q2, q3, q4, q5, q6, ⟨by simp only [ExecCost.add, hbl0, Nat.zero_add]; omega, by simp only [ExecCost.add, hbl0, Nat.zero_add]; omega⟩⟩
  rw [show Sparse.saveM (runM 3 0 lf c es) (startOf cs lf c) = pure () >>= fun _ => Sparse.saveM (runM 3 0 lf c es) (startOf cs lf c) from (pure_bind _ _).symm]
  refine (HybRun.bind_flat (m₂ := 3254 + 6*r + b*42) hPre fun s5 _ c0 ⟨p5, R5, M5, V5, v5, P5, hc0⟩ _ => ?_).conseq (by omega) (fun _ _ _ h _ => h)
  have H := h.keep R5
  have run := SparsePad.saveM_run C p5 H.r2 H.r8 H.r18 H.r20 H.r21 H.r19 H.r27 v5 V5 P5 hR
  refine run.conseq le_rfl ?_
  rintro t y k ⟨D, hkc, hkb⟩ _
  refine ⟨D.hp,D.nd,R5.trans D.fr.1 (fun _ h => h) (fun _ h => h),fun z hz => ?_,D.slots,D.pair,?_⟩
  · rw [D.fr.2 _ (by simp [SparsePad.changes,SparsePad.scratch] at hz ⊢; tauto),M5 z (by simp at hz ⊢; tauto)]
  · have h0c := hc0.1; have h0b := hc0.2
    refine ⟨?_, ?_⟩
    · simp only [ExecCost.add, show c0.blocks = 0 by omega, Nat.zero_add] at h0c ⊢
      omega
    · simp only [ExecCost.add, show c0.blocks = 0 by omega, Nat.zero_add]; exact hkb

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1SparseChain

section E1SparseLeafLoop
namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (foldChainM pairOf)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

open SparsePad (W Context row)
open FtsOwn (Nd)
set_option maxHeartbeats 1500000
open SparseAt (addr)

abbrev Hist := List (Node × List Node)
def withoutSlots (xs : Hist) := xs.map fun y => (y.1,y.1)
def leafArea (lf : Nat) := (addr lf 0 0,addr (lf+1) 0 0)
abbrev leafMem (F lf : Nat) := [(0x1000,0x1060),(0x1600,0x1780),(0x3600,0x38d0),leafArea lf,(F-32,F+128)]

/-- Use the current memory in the old invariant. The frame below tracks exactly the
additional checkpoint writes, and the saved registers still refer to the entry state. -/
def regStart (s t : MachineState) := {s with mem := t.mem}

structure Cached (F lf : Nat) (cb : Word) (s : MachineState) (i : Nat) (xs : Hist) (t : MachineState) : Prop where
  inv : LeafInv F 3 0 lf 0 cb (regStart s t) i (withoutSlots xs) t
  mem : MemEqOutside (leafMem F lf) s t
  slots : ∀ j < i, ∀ k < 7, Nd t (addr lf j k) (((xs.getD j (0,[])).2).getD k 0)

theorem without_fst (xs : Hist) : (withoutSlots xs).map Prod.fst = xs.map Prod.fst := by
  rw [withoutSlots,List.map_map]; rfl

theorem Cached.len {F lf i : Nat} {s t : MachineState} {cb : Word} {xs : Hist} (I : Cached F lf cb s i xs t) :
    xs.length = i := by simpa [withoutSlots] using I.inv.len

theorem cached_step {F lf : Nat} {cb : Word} (cs : List Nat) (s : MachineState)
    (hlf : lf < htN 3) (hF8 : F%8 = 0) (hFlo : VM_HI + 32 ≤ F) (hFhi : F+128 ≤ 2^24)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs)
    (i : Nat) (xs : Hist) (t : MachineState) (hi : i < htL 3) (J : Cached F lf cb s i xs t)
    (es : List Node) (hes : foldA 3 ≤ i → es = (xs.map Prod.fst).take (foldA 3)) {r a b : Nat} (hR : Rt 3 i r a b) :
    HybRun t (Sparse.saveM (runM 3 0 lf i es) (startOf cs lf i)) (5434+6*r+b*42)
      (fun u y c => Cached F lf cb s (i+1) (xs ++ [y]) u ∧ Cost c (6322+6*r+b*42) 42) := by
  have I := J.inv
  have hFlo' := hFlo; unfold VM_HI at hFlo'
  have C : Context F lf i := ⟨hF8,by unfold VM_HI; omega,hFhi,hlf,hi⟩
  have pre : FoldPre t 3 0 i es := fun h => by rw [hes h,← without_fst]; exact I.pre (by decide) h
  have hb : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 ∨ cb.toNat = 0x6400 := by rcases hcb with rfl | rfl | rfl <;> decide
  have lf' : lf < 412 := hlf
  have i' : i < 22 := hi
  have run := sparseChain cs es hR t (by rw [I.pc,if_pos hi]) I.regs C hFlo hcb
    (coef_keep J.mem hcs hcb (by simp [leafMem,leafArea,addr]; omega)) pre
  refine (HybRun.then_steps_var27 (M := 10) run ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro u y c ⟨p1,n1,r1,m1,o1,oP,c1⟩ _
  obtain ⟨v,st,p2,r2,m2,x27,x24,g0,g1⟩ := lfH_spec u p1 (I.regs.keep r1) hi (by decide)
  refine ⟨10,10,v,le_rfl,st,fun hk hc_h _ hcy_h => ⟨?_,?_⟩⟩
  · have R := I.regs.keep r1
    have k : ∀ r, r ∉ [Reg.x5, .x6, .x24, .x27] → v.getReg r = u.getReg r := r2
    have M : ∀ z : Word, (z.toNat < 0x1000 ∨ 0x1060 ≤ z.toNat) →
        (z.toNat < 0x3600 ∨ 0x38d0 ≤ z.toNat) → (z.toNat < 0x1610+16*i ∨ 0x1620+16*i ≤ z.toNat) →
        (z.toNat < F-32 ∨ F ≤ z.toNat) → (z.toNat < F+104 ∨ F+128 ≤ z.toNat) →
        (z.toNat < addr lf i 0 ∨ addr lf i 0 + 224 ≤ z.toNat) → v.getMem z = t.getMem z := by
      intro z h1 h2 h3 h4 h5 h6
      rw [m2 z (by simp only [List.forall_mem_singleton]; exact h3), m1 z]
      exact List.forall_mem_cons.mpr ⟨h1,List.forall_mem_cons.mpr ⟨h2,List.forall_mem_cons.mpr
        ⟨h6,List.forall_mem_cons.mpr ⟨h4,List.forall_mem_singleton.mpr h5⟩⟩⟩⟩
    have hlen := I.len
    have len := J.len
    refine ⟨?_,fun z hz => ?_,fun j hj k' hk' => ?_⟩
    · rw [show withoutSlots (xs ++ [y]) = withoutSlots xs ++ [(y.1,y.1)] by simp [withoutSlots]]
      refine ⟨p2,⟨(k _ (by decide)).trans R.r2,(k _ (by decide)).trans R.r8,(k _ (by decide)).trans R.r9,
        (k _ (by decide)).trans R.r18,(k _ (by decide)).trans R.r19,(k _ (by decide)).trans R.r20,
        (k _ (by decide)).trans R.r21,(k _ (by decide)).trans R.r22,x27⟩,by simp [hlen],?_,
        (I.keep.trans r1 (fun _ h => h) (by decide)).trans r2 (fun _ h => h) (by decide),fun _ _ => rfl,
        fun p hp => ?_,fun j hj => ?_,fun n h1 h2 h3 => ?_,fun h => absurd rfl h,fun h => ?_⟩
      · rw [x24,r1 .x24 (by decide),I.hi,n1.2.2,List.map_append,List.map_singleton,
          ← hiMaskOf_or_append _ _ (by rw [List.length_map]; omega),List.length_map,hlen]
      · have h104 : p.2 ≤ 96 := by revert p; decide
        rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega)
          (by natw; omega) (by natw; unfold addr; omega),I.saved p hp]; rfl
      · rw [getD_snoc _ _ _ _ (by omega),hlen]
        split_ifs with h
        · rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; unfold addr; omega),
            M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; unfold addr; omega)]
          exact I.ends j h
        · obtain rfl : j = i := by omega
          exact ⟨g0.trans n1.1,g1.trans n1.2.1⟩
      · rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; unfold addr; omega)]
        exact I.zero n (by omega) h2 h3
      · rw [List.map_append,List.take_append_of_le_length (by rw [List.length_map]; omega),without_fst,← hes (by omega)]
        exact pairKeep (by decide) (oP (by omega)) m2 (by simp only [List.forall_mem_singleton]; omega)
    · have hh := hz
      simp [leafMem,leafArea,addr] at hh
      exact (M z (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold addr; omega)).trans (J.mem z hz)
    · rw [getD_snoc _ _ _ _ (by omega),len]
      split_ifs with h
      · have mv : MemEqOutside [(0x1000,0x38d0),row lf i,(F-32,F+128)] t v := by
          intro z hz
          simp [row] at hz
          exact M z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        exact (J.slots j h k' hk').frame mv (by unfold addr; omega) (by simp [row,addr]; omega)
      · obtain rfl : j = i := by omega
        exact (o1 k' hk').frame m2 (by unfold addr; omega) (by simp [addr]; omega)
  · have h1c := c1.1; have h1b := c1.2
    exact ⟨by simp only [ExecCost.add, Nat.add_zero]; omega, by simp only [ExecCost.add, Nat.add_zero]; omega⟩

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1SparseLeafLoop

section E1SparseLeaf
namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (foldChainM pairOf)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

open SparsePad (W Context row)
open FtsOwn (Nd)
set_option maxHeartbeats 1200000
open SparseAt (addr)
open SgTop Corr

def validHist (x : Node × List Node) := ∀ n ∈ x.2, InChain n

theorem save_in (run : Sparse.Run) (h : ∀ j n x, InChain x → Leaves InChain (run j n x))
    (x : Node) (hx : InChain x) : Leaves validHist (Sparse.saveM run x) := by
  refine lv_bind (h _ _ _ hx) fun a ha => lv_bind (h _ _ _ ha) fun b hb =>
    lv_bind (h _ _ _ hb) fun c hc => lv_bind (h _ _ _ hc) fun d hd =>
    lv_bind (h _ _ _ hd) fun e he => lv_bind (h _ _ _ he) fun y hy => lv_pure ?_
  simp [validHist,hx,ha,hb,hc,hd,he,hy]

abbrev Res := (Node × List Node) × Sparse.Slots
def slotsAt (t : MachineState) (lf : Nat) (cache : Sparse.Slots) : Prop :=
  ∀ c < htL 3, ∀ k < 7, InChain (Sparse.read cache c k) ∧ Nd t (addr lf c k) (Sparse.read cache c k)

abbrev lowSave (lf : Nat) (cs : List Nat) (c : Nat) :=
  Sparse.saveM (htChainM 3 0 lf c) (startOf cs lf c)
abbrev highSave (lf : Nat) (cs : List Nat) (es : List Node) (c : Nat) :=
  Sparse.saveM (Scheme.Fold.foldChainM 3 0 lf c es) (startOf cs lf c)

theorem asPath {α : Type} {P : α → Prop} {x : OracleComp HashSpec α} (h : Leaves P x) : PathInv P x := h

theorem validLoop {f : Nat → OracleComp HashSpec (Node × List Node)} {n i m : Nat}
    {P : MachineState → Hist → ExecCost → Prop} {t : MachineState}
    (h : HybRun t (seqM f n i) m P) (r : ∀ j, Leaves validHist (f j)) :
    HybRun t (seqM f n i) m (fun u xs c => P u xs c ∧ ∀ x ∈ xs, validHist x) :=
  fun h0 hm => ((h h0 hm).inv (asPath (lv_seq' (f := f) (P := validHist) (0,[]) n i r))).conseq le_rfl
    fun _ _ _ ⟨⟨g', hm', hp⟩, _, hv⟩ _ => ⟨g', hm', hp, hv⟩

section
variable {F lf : Nat} {s : MachineState} {cb : Word} (cs : List Nat) (hlf : lf < htN 3) (f8 : F%8 = 0)
    (hlo : VM_HI + 32 ≤ F) (hi : F+128 ≤ 2^24) (hcb : CBuf cb) (hcs : CoefAt s cb cs)
include hlf f8 hlo hi hcb hcs

theorem lowLoop (t : MachineState) (I0 : Cached F lf cb s 0 [] t) :
    HybRun t (seqM (lowSave lf cs) (foldA 3) 0) (foldA 3*7294) (fun u ws c =>
      Cached F lf cb s (foldA 3) ws u ∧ Cost c (foldA 3*8182) (foldA 3*42) ∧ ∀ x ∈ ws, validHist x) := by
  have step := cached_step (F := F) cs s hlf f8 hlo hi hcb hcs
  have loop1 := hyb_seqM_run (f := lowSave lf cs) (I := Cached F lf cb s)
    (n := foldA 3) (m := 7294) (K := 8182) (B := 42)
    (fun i xs t hi I => by
      have r := step i xs t (lt_trans hi (by decide)) I [] (fun h => absurd h (by omega)) (Or.inl ⟨hi,rfl,rfl,rfl⟩)
      have e : runM 3 0 lf i [] = htChainM 3 0 lf i := by funext j n x; simp [runM,hi]
      rw [e] at r; exact r) (foldA 3) 0 [] t rfl I0
  have check : ∀ i, Leaves validHist (lowSave lf cs i) := fun i =>
    save_in (htChainM 3 0 lf i) (fun j n => htChain_in 3 0 lf i n j) (startOf cs lf i) (start_in cs lf i)
  refine (validLoop loop1 check).conseq le_rfl ?_
  rintro u ws c ⟨⟨I,hc⟩,h⟩ _
  exact ⟨by rwa [List.nil_append] at I,hc,h⟩

theorem highLoop (t1 : MachineState) (ws : Hist) (I1 : Cached F lf cb s (foldA 3) ws t1) :
    HybRun t1 (seqM (highSave lf cs (ws.map Prod.fst)) 3 (foldA 3)) (34606 + 2*9550)
      (fun u ys c => Cached F lf cb s (htL 3) (ws ++ ys) u ∧ Cost c (35494 + 2*10438) (3*42) ∧
        ∀ x ∈ ys, validHist x) := by
  have step := cached_step (F := F) cs s hlf f8 hlo hi hcb hcs
  have hes : (ws.map Prod.fst).take (foldA 3) = ws.map Prod.fst := List.take_of_length_le (by rw [List.length_map,I1.len])
  let J := fun i xs t => Cached F lf cb s i xs t ∧ foldA 3 ≤ i ∧ (xs.map Prod.fst).take (foldA 3) = ws.map Prod.fst
  have step2 : ∀ {r a b : Nat} i xs t, i < htL 3 → J i xs t → Rt 3 i r a b →
      HybRun t (highSave lf cs (ws.map Prod.fst) i) (5434+6*r+b*42) (fun u y c =>
        (foldA 3 < i+1 ∧ J (i+1) (xs ++ [y]) u) ∧ Cost c (6322+6*r+b*42) 42) := by
    rintro r a b i xs t hi ⟨I,h1,h2⟩ hR
    have r' := step i xs t hi I (ws.map Prod.fst) (fun _ => h2.symm) hR
    have e : runM 3 0 lf i (ws.map Prod.fst) = Scheme.Fold.foldChainM 3 0 lf i (ws.map Prod.fst) := by
      funext j n x; simp [runM,Nat.not_lt.mpr h1]
    rw [e] at r'
    refine r'.conseq le_rfl ?_
    rintro u y c ⟨L,hc⟩ _
    exact ⟨⟨by omega,L,by omega,by rw [List.map_append,List.take_append_of_le_length (by rw [List.length_map,I.len]; exact h1),h2]⟩,hc⟩
  have loop2 := hyb_seqM_run_first (f := highSave lf cs (ws.map Prod.fst)) (n := htL 3)
    (I := fun i xs t => foldA 3 < i ∧ J i xs t)
    (m := 9550) (K := 10438) (B := 42) (m0 := 34606) (K0 := 35494)
    (fun i xs t hi ⟨h0,I⟩ => step2 i xs t hi I (Or.inr (Or.inr ⟨h0,rfl,rfl,rfl⟩))) 2 (foldA 3) ws t1 rfl
    (step2 (foldA 3) ws t1 (by decide) ⟨I1,le_rfl,hes⟩ (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩)))
  have check : ∀ i, Leaves validHist (highSave lf cs (ws.map Prod.fst) i) := fun i =>
    save_in (Scheme.Fold.foldChainM 3 0 lf i (ws.map Prod.fst)) (fun j n => foldChain_in 3 0 lf i (ws.map Prod.fst) n j)
      (startOf cs lf i) (start_in cs lf i)
  refine (validLoop loop2 check).conseq le_rfl ?_
  rintro u ys c ⟨⟨⟨_,I,_,_⟩,hc⟩,h⟩ _
  exact ⟨I,hc,h⟩
end

theorem sparseLeaf (s : MachineState) (hpc : s.pc = SG_PC_ht_leaf)
    (lf : Nat) (cs : List Nat) (cb : Word) (hlf : lf < htN 3) (hcb : CBuf cb)
    (hcs : CoefAt s cb cs) (hsp : StackOK s 160) (hvm : VM_HI + 160 ≤ (s.getReg .x2).toNat)
    (ha0 : s.getReg .x10 = 3#64) (ha1 : s.getReg .x11 = 0#64)
    (ha2 : s.getReg .x12 = W lf) (ha3 : s.getReg .x13 = 0#64) (ha4 : s.getReg .x14 = W (htL 3))
    (ha5 : s.getReg .x15 = W (htW 3 - 1)) (ha6 : s.getReg .x16 = cb) :
    HybRun s (Sparse.leafM lf cs) 198000 (fun t r c =>
      Ret s t callerClob [(0x1000,0x1060),(0x1600,0x1780),(0x3600,0x38d0),leafArea lf,stk s 160] ∧
      NodeRegs t .x10 .x11 .x12 r.1.1 ∧ InLeaf 3 r.1.1 ∧ slotsAt t lf r.2 ∧ Cost c 218000 926) := by
  obtain ⟨sp8,_,sphi⟩ := hsp
  obtain ⟨F,hF⟩ : ∃ F, (s.getReg .x2).toNat = F+128 := ⟨(s.getReg .x2).toNat-128,by unfold VM_HI at hvm; omega⟩
  have hx2 : s.getReg .x2 = W (F+128) := by rw [← hF,W,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [hF] at sp8 sphi hvm
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hlo : VM_HI + 32 ≤ F := by omega
  have hlo0 : VM_HI ≤ F := by omega
  have hi : F+128 ≤ 2^24 := sphi
  have hl : lf < 412 := hlf
  obtain ⟨t,a1,p1,r1,m1,R1,x24,S1,z1⟩ := lfP_spec (l := 3) (tree := 0) (sv := 0) s hpc hx2 (by omega) hlo0 sphi ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have I0 : Cached F lf cb s 0 [] t := by
    refine ⟨⟨p1,R1,rfl,x24,r1,fun _ _ => rfl,S1,fun _ h => absurd h (by omega),fun n h1 h2 h3 => z1 n (by omega) h2 h3,
      fun h => absurd rfl h,fun h => absurd h (by decide)⟩,m1.mono fun a ha => ?_,fun _ h => absurd h (by omega)⟩
    simp [leafMem] at ha ⊢
    omega
  have loop1 := lowLoop cs hlf (by omega) hlo hi hcb hcs t I0
  have eq : Sparse.leafM lf cs = (seqM (lowSave lf cs) (foldA 3) 0 >>= fun ws =>
      seqM (highSave lf cs (ws.map Prod.fst)) 3 (foldA 3) >>= fun ys =>
      hQuery (Scheme.Fold.wireFoldLeaf 3 0 lf (ys.map Prod.fst)) >>= fun ans => Scheme.Fold.leafFinM 3 0 lf ans >>= fun nd =>
      pure ((nd,(ws ++ ys).map Prod.fst),(ws ++ ys).map Prod.snd)) := rfl
  rw [eq]
  have hLoops : HybRun t (seqM (lowSave lf cs) (foldA 3) 0 >>= fun ws =>
      seqM (highSave lf cs (ws.map Prod.fst)) 3 (foldA 3) >>= fun ys =>
      hQuery (Scheme.Fold.wireFoldLeaf 3 0 lf (ys.map Prod.fst)) >>= fun ans => Scheme.Fold.leafFinM 3 0 lf ans >>= fun nd =>
      pure ((nd,(ws ++ ys).map Prod.fst),(ws ++ ys).map Prod.snd))
      (foldA 3 * 7294 + ((34606 + 2 * 9550) + 1500))
      (fun v r c' =>
        Ret s v callerClob [(0x1000,0x1060),(0x1600,0x1780),(0x3600,0x38d0),leafArea lf,stk s 160] ∧
        NodeRegs v .x10 .x11 .x12 r.1.1 ∧ InLeaf 3 r.1.1 ∧ slotsAt v lf r.2 ∧ Cost c' 213428 926) := by
    refine HybRun.bind_flat (m₂ := (34606 + 2*9550) + 1500) loop1 ?_
    rintro t1 ws c1 ⟨I1,hc1,rw1⟩ _
    have loop2 := highLoop cs hlf (by omega) hlo hi hcb hcs t1 ws I1
    refine HybRun.bind_flat (m₂ := 1500) loop2 ?_
    rintro u ys c ⟨I,hc,rw2⟩ _
    have hys : ((withoutSlots (ws ++ ys)).drop (foldA 3)).map Prod.fst = ys.map Prod.fst := by
      rw [List.map_drop,without_fst,← List.map_drop,← I1.len,List.drop_left]
    have tail := (leafTail_spec (F := F) (l := 3) (lf := lf) (tree := 0) (sv := 0) (cb := cb) (regStart s u) (by decide) (by omega) (by omega) hlo0 sphi (by decide)
      (fun h => absurd rfl h) hx2 (withoutSlots (ws ++ ys)) u I.inv).map
      (fun nd => ((nd,(ws ++ ys).map Prod.fst),(ws ++ ys).map Prod.snd))
    rw [map_eq_bind_pure_comp,bind_assoc,hys] at tail
    refine tail.conseq le_rfl ?_
    rintro v r c2 ⟨nd,⟨q1,q2,q3,q4,qi,_,q6⟩,rfl⟩ _
    refine ⟨⟨q1,q2,fun a ha => ?_⟩,q4,qi,fun j hj k hk => ?_,?_⟩
    · simp [stk,hF] at ha
      exact (q3 a (by simp [saveR]; omega)).trans (I.mem a (by simp [leafMem]; omega))
    · have e : ((ws ++ ys).map Prod.snd).getD j [] = ((ws ++ ys).getD j (0,[])).2 := by
        rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]; cases (ws ++ ys)[j]? <;> rfl
      change InChain (Sparse.read ((ws ++ ys).map Prod.snd) j k) ∧ Nd v _ (Sparse.read ((ws ++ ys).map Prod.snd) j k)
      unfold Sparse.read
      rw [e]
      have hmem : (ws ++ ys).getD j (0,[]) ∈ ws ++ ys := by
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [I.len]; exact hj)]
        exact List.getElem_mem ..
      have valid : validHist ((ws ++ ys).getD j (0,[])) := (List.mem_append.mp hmem).elim (rw1 _) (rw2 _)
      change j < 22 at hj
      exact ⟨getD_in (L := ((ws ++ ys).getD j (0,[])).2) zero_chain valid k,(I.slots j hj k hk).frame (s := u) q3
        (by unfold addr; omega) (by unfold VM_HI at hlo; simp [saveR,addr]; omega)⟩
    · exact cost_mono (cost_add hc1 (cost_add hc q6)) (by decide) (by decide)
  refine (hybPre a1 hLoops fun v r c0 c' _ hc0 hbl0 _ ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, ?_⟩).conseq (by decide) (fun _ _ _ h _ => h)
  have h5c := h5.1; have h5b := h5.2
  exact ⟨by simp only [ExecCost.add, hbl0, Nat.zero_add]; omega, by simp only [ExecCost.add, hbl0, Nat.zero_add]; omega⟩

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1SparseLeaf

section E1SparseRows
namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
open SparseAt (addr)
open FtsOwn (Nd)

abbrev topW (F : Nat) := (0xde0000,0xfcfb00) :: treeW F 3 0x50000 none
abbrev TopCtx (s : MachineState) (F M : Nat) (seed : BitVec 128) :=
  TreeCtx s F 3 0 0x50000 M (optR none) (optR none) seed none none []

structure Rows (F M : Nat) (s : MachineState) (i : Nat) (xs : List Res) (t : MachineState) : Prop where
  inv : LeavesInv F 3 0 0x50000 M (optR none) (optR none) none (regStart s t) i (xs.map Prod.fst) t
  mem : MemEqOutside (topW F) s t
  slots : ∀ j < i, slotsAt t j ((xs.getD j ((0,[]),[])).2)

variable {s t : MachineState} {F M : Nat} {seed : BitVec 128} {xs : List Res} {i : Nat}
theorem Rows.len (I : Rows F M s i xs t) : xs.length = i := by simpa using I.inv.len

theorem metaSame {a b : MachineState} (eq : ∀ x, b.getMem x = a.getMem x) (h : MetaR a M 3) : MetaR b M 3 :=
  ⟨(eq _).trans h.m0,(eq _).trans h.m8,(eq _).trans h.m24,(eq _).trans h.m32,(eq _).trans h.m104,(eq _).trans h.m112⟩

theorem topStill (C : TopCtx s F M seed) (low : VM_HI + 160 ≤ F) (mem : MemEqOutside (topW F) s t) :
    TopCtx (regStart s t) F M seed := by
  have K : ∀ a : Word, a.toNat < 0x1000 ∨ F+112 ≤ a.toNat → t.getMem a = s.getMem a := fun a ha =>
    mem a (by unfold VM_HI at low; simp [topW,treeW,opR,htHeight]; omega)
  have hM := C.Mlo
  have hi := C.Mhi
  unfold MEMORY_BYTES at hi
  refine ⟨C.hl,C.F8,C.Flo,C.Fhi,C.M8,C.Mlo,C.Mhi,C.hH,?_,?_,by simp,by simp,C.hds,C.hpr,C.hprg,C.hop⟩
  · obtain ⟨a,b,c,d,e,f⟩ := C.row
    refine metaSame (a := t) (fun _ => rfl) ?_
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> rw [K _ (by natw; omega)] <;> assumption
  · change SkSeedInMem t seed
    exact ⟨(K _ (by left; decide)).trans C.seedm.1,(K _ (by left; decide)).trans C.seedm.2⟩

theorem slotsKeep {j : Nat} {cs : Sparse.Slots} (hj : j < htN 3) (old : slotsAt s j cs)
    (keep : ∀ a : Word, addr j 0 0 ≤ a.toNat → a.toNat < addr (j+1) 0 0 → t.getMem a = s.getMem a) :
    slotsAt t j cs := by
  intro c hc k hk
  obtain ⟨h,nd⟩ := old c hc k hk
  change j < 412 at hj
  change c < 22 at hc
  refine ⟨h,(keep _ ?_ ?_).trans nd.1,(keep _ ?_ ?_).trans nd.2.1,(keep _ ?_ ?_).trans nd.2.2⟩ <;>
    simp only [BitVec.toNat_ofNat,addr] <;> rw [Nat.mod_eq_of_lt (by omega)] <;> omega

theorem getSparse (C : TopCtx s F M seed) (low : VM_HI + 160 ≤ F) (co : List Nat) (cb : Word)
    (hcb : cb = coefBufA ∨ cb = coefBufB) (hi : i < htN 3) (J : Rows F M s i xs t)
    (hpc : t.pc = SG_PC_ht_tree + 0x84#64) (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    HybRun t (Sparse.leafM i co) 198275 (fun u a c => u.pc = SG_PC_ht_tree + 0xcc#64 ∧
      NodeRegs u .x10 .x11 .x12 a.1.1 ∧ RegsPreserved callerClob t u ∧
      MemEqOutside [(0x1000,0x1060),(0x1600,0x1780),(0x3600,0x38d0),leafArea i,(F-160,F)] t u ∧
      InLeaf 3 a.1.1 ∧ slotsAt u i a.2 ∧ Cost c 218297 926) := by
  have I := J.inv
  have hMlo : VM_HI ≤ M := by have := C.Mlo; omega
  have S1 : MetaR t M 3 := metaSame (a := regStart s t) (fun _ => rfl) (topStill C low J.mem).row
  have ne : BitVec.ofNat 64 i ≠ optR none := fun h => by
    obtain ⟨_,no,_⟩ := (C.hpr i (lt_trans hi (by decide))).mp h
    cases no
  obtain ⟨t1,a1,p1,r1,m1⟩ := trD_spec t hpc I.regs
  rw [if_neg ne] at p1
  obtain ⟨t2,a2,p2,r2,m2,x13⟩ := trF_spec t1 p1 (I.regs.keep r1 (by decide))
  rw [if_neg ne] at p2
  have M2 : ∀ a, t2.getMem a = t.getMem a := fun a => (m2 a).trans (m1 a)
  have R2 : RegsPreserved [.x13] t t2 := r1.trans r2 (by decide) (fun _ h => h)
  have mk : MetaR t2 M 3 := ⟨(M2 _).trans S1.m0,(M2 _).trans S1.m8,(M2 _).trans S1.m24,
    (M2 _).trans S1.m32,(M2 _).trans S1.m104,(M2 _).trans S1.m112⟩
  obtain ⟨t4,a4,p4,r4,m4,x10,x11,x12,x14,x15,x16⟩ := trH_spec t2 p2 (I.regs.keep R2 (by decide)) mk C.hl C.M8 hMlo C.Mhi
  obtain ⟨t5,a5,p5,ra5,r5,m5⟩ := cold_call_step sg_tree_c1 (htTree_cold_all 50 (by decide)) t4 p4
  have M5 : ∀ a, t5.getMem a = t.getMem a := fun a => (m5 a).trans ((m4 a).trans (M2 a))
  have R5 : RegsPreserved callerClob t t5 := (R2.trans r4 (c := callerClob) (by decide) (by decide)).trans r5 (fun _ h => h) (by decide)
  have k5 : ∀ r ≠ Reg.x1, t5.getReg r = t4.getReg r := fun r hr => r5 r (by simpa using hr)
  have hFh := C.Fhi
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have sp5 : (t5.getReg .x2).toNat = F := by rw [(I.regs.keep R5 (by decide)).r2,BitVec.toNat_ofNat]; unfold VM_HI at low; omega
  have run := sparseLeaf t5 p5 i co cb hi (cbuf hcb) (coef_keep (rs := []) (fun a _ => M5 a) hco (cbuf hcb) (by simp))
    ⟨by rw [sp5]; exact C.F8,by rw [sp5]; unfold VM_HI at low; omega,by rw [sp5]; omega⟩ (by rwa [sp5])
    ((k5 _ (by decide)).trans x10) ((k5 _ (by decide)).trans x11) ((k5 _ (by decide)).trans x12)
    ((k5 _ (by decide)).trans ((r4 _ (by decide)).trans x13)) ((k5 _ (by decide)).trans x14)
    ((k5 _ (by decide)).trans x15) ((k5 _ (by decide)).trans (x16.trans ((R2 _ (by decide)).trans h23)))
  refine (hybPre (((a1.trans a2).trans a4).trans a5) run fun u a c0 c' _ hc0 hbl0 _ ⟨⟨q1,q2,q3⟩,q4,q5,q6,q7⟩ => ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rw [stk,sp5] at q3
  have h7c := q7.1; have h7b := q7.2
  exact ⟨by rw [q1,ra5]; decide,q4,R5.trans q2 (fun _ h => h) (fun _ h => h),
    fun b hb => (q3 b hb).trans (M5 b),q5,q6,
    ⟨by simp only [ExecCost.add, hbl0, Nat.zero_add]; omega, by simp only [ExecCost.add, hbl0, Nat.zero_add]; omega⟩⟩

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1SparseRows

section E1SparseRowStep
namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
open SparseAt (addr)
open FtsOwn (Nd)

variable {s : MachineState} {F M : Nat} {seed : BitVec 128}

theorem rowStep (C : TopCtx s F M seed) (low : VM_HI + 160 ≤ F) (co : List Nat) (cb : Word)
    (hcb : cb = coefBufA ∨ cb = coefBufB) (i : Nat) (xs : List Res) (t : MachineState)
    (hi : i < htN 3) (J : Rows F M s i xs t) (hpc : t.pc = SG_PC_ht_tree + 0x84#64) (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    HybRun t (Sparse.leafM i co) 198925 (fun u a c =>
      u.pc = SG_PC_ht_tree + (if i + 1 < htN 3 then 0x50#64 else 0x118#64) ∧
      Rows F M s (i + 1) (xs ++ [a]) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co ∧ Cost c 218999 926) := by
  have I := J.inv
  have hN := htN_bd C.hl
  have hb := leafSlot_bd C.hl hi
  have hb' : 2 ^ htHeight 3 = 512 := rfl
  have hi' : i < 412 := hi
  have hMh := C.Mhi
  have hMl := C.Mlo
  have hMlo : VM_HI ≤ M := by omega
  have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  rw [hmb] at hMh
  have hhb : htHeight 3 ≤ 10 := by decide
  refine (HybRun.then_steps_var27 (M := 26) (getSparse C low co cb hcb hi J hpc h23 hco) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro t1 a c ⟨p1, v1, r1, m1, lt1, o1, c1⟩ _
  have kR : ∀ r ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22], r ∉ callerClob := by decide
  have mem1 : MemEqOutside (topW F) s t1 := fun b h => by
    rw [m1 b, J.mem b h]
    simp [topW,treeW,leafArea,addr] at h ⊢
    omega
  have R1 := I.regs.keep r1 kR
  obtain ⟨t2, a2, p2, r2, m2, x10, x11, x13, x14, x15⟩ := trR_spec t1 p1 R1 (metaSame (a := regStart s t1) (fun _ => rfl) (topStill C low mem1).row) C.M8 hMlo C.Mhi
  obtain ⟨t3, a3, p3, ra3, r3, m3⟩ := cold_call_step sg_tree_c2 (htTree_cold_all 56 (by decide)) t2 p2
  obtain ⟨t4, a4, y10, y11, p4, r4, m4⟩ := leafPos_cold t3 p3 3 i C.hl hi ((r3 _ (by decide)).trans x10) ((r3 _ (by decide)).trans x11)
  have M4 : ∀ b, t4.getMem b = t1.getMem b := fun b => (m4 b (by simp)).trans ((m3 b).trans (m2 b))
  have R4 : RegsPreserved callerClob t1 t4 := (r2.trans r3 (c := callerClob) (by decide) (by decide)).trans r4 (fun _ h => h) (by decide)
  obtain ⟨t5, a5, p5, r5, m5, z22, g0, g8, g16⟩ := trS_spec t4 (by rw [p4, ra3]; decide) (R1.keep R4 kR)
    (metaSame (a := regStart s t4) (fun _ => rfl) (topStill C low (t := t4) (fun b hb => (M4 b).trans (mem1 b hb))).row) C.M8 hMlo C.Mhi (by omega) (by omega) hb.2.2.1 hhb hb.2.2.2 (by omega) hN y10 y11
  have k4 : ∀ r ∈ [Reg.x13, .x14, .x15], t4.getReg r = t2.getReg r := by
    intro r hr
    have h1 : ∀ r ∈ [Reg.x13, .x14, .x15], r ∉ [Reg.x5, .x10, .x11] ∧ r ∉ [Reg.x1] := by decide
    exact (r4 r (h1 r hr).1).trans (r3 r (h1 r hr).2)
  have R5 : RegsPreserved (.x22 :: callerClob) t t5 :=
    ((r1.trans R4 (fun _ h => h) (fun _ h => h)).trans r5 (c := .x22 :: callerClob) (fun _ h => List.mem_cons_of_mem _ h) (by decide))
  have M5 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), leafArea i, (F - 160, F), (0x50000 + 32 * leafSlot 3 i, 0x50000 + 32 * leafSlot 3 i + 32)] t t5 := fun b hb => by
    rngs at hb
    rw [m5 b (by rngs; exact hb.2.2.2.2.2), M4, m1 b (by rngs; exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1⟩)]
  have hlen := I.len
  have K : ∀ b : Word, 0x38d0 ≤ b.toNat → (b.toNat < 0xde0000 ∨ 0xfcfb00 ≤ b.toNat) →
      (b.toNat < 0x50000 + 32 * leafSlot 3 i ∨ 0x50000 + 32 * leafSlot 3 i + 32 ≤ b.toNat) →
      (b.toNat < F - 160 ∨ F ≤ b.toNat) → t5.getMem b = t.getMem b := fun b h1 h2 h3 h4 =>
        M5 b (by simp [leafArea,addr]; omega)
  refine ⟨26, 26, t5, le_rfl, PSteps.of_eq (((a2.trans a3).trans a4).trans a5) rfl rfl,
    fun hk hc_s _ hcy_s => ⟨p5, ?_, (R5 _ (by decide)).trans h23, ?_, ?_⟩⟩
  · refine ⟨?_,fun b h => (M5 b ?_).trans (J.mem b h),?_⟩
    · rw [List.map_append,List.map_singleton]
      have S := I.regs
      refine ⟨⟨(R5 _ (by decide)).trans S.r2, (R5 _ (by decide)).trans S.r8, (R5 _ (by decide)).trans S.r9, (R5 _ (by decide)).trans S.r18,
        (R5 _ (by decide)).trans S.r19, (R5 _ (by decide)).trans S.r20, (R5 _ (by decide)).trans S.r21, z22⟩,
        I.keep.trans R5 (fun _ h => h) (by decide), fun _ _ => rfl, fun p hp => ?_, ?_, by simp [hlen], ?_, fun j hj => ?_, by simp⟩
      · have h104 : p.2 ≤ 80 := by revert p; decide
        unfold VM_HI at low
        rw [K _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega)]
        exact I.saved p hp
      · unfold VM_HI at low
        rw [K _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega)]
        exact I.tab
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact I.lt x h
        · rw [List.mem_singleton.mp h]; exact lt1
      · rw [getD_snoc _ _ _ _ (by omega), hlen]
        split_ifs with h
        · have hne := leafSlot_inj C.hl (by omega : j < htN 3) hi (by omega)
          have hbj := leafSlot_bd C.hl (by omega : j < htN 3)
          obtain ⟨e0, e8, e16⟩ := I.nodes j h
          unfold VM_HI at low
          refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega)] <;> assumption
        · obtain rfl : j = i := by omega
          exact ⟨g0.trans ((k4 _ (by decide)).trans (x13.trans v1.1)), g8.trans ((k4 _ (by decide)).trans (x14.trans v1.2.1)),
            g16.trans ((k4 _ (by decide)).trans (x15.trans v1.2.2))⟩
    · simp [topW,treeW,leafArea,addr] at h ⊢
      omega
    · intro j hj
      have len := J.len
      rw [getD_snoc _ _ _ _ (by omega),len]
      split_ifs with h
      · refine slotsKeep (by omega : j < htN 3) (J.slots j h) ?_
        intro b h1 h2
        apply M5
        unfold VM_HI at low
        simp [leafArea,addr] at h1 h2 ⊢
        omega
      · obtain rfl : j = i := by omega
        refine slotsKeep hi o1 ?_
        intro b h1 h2
        rw [m5 b,M4]
        simp [addr] at h1 h2 ⊢
        omega
  · have hcl := hco.len
    have hbn : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 := by rcases hcb with rfl | rfl <;> decide
    unfold VM_HI at low
    refine coef_keep M5 hco (cbuf hcb) ?_
    simp [leafArea,addr]
    omega
  · have h1c := c1.1; have h1b := c1.2
    exact ⟨by simp only [ExecCost.add, Nat.add_zero]; omega, by simp only [ExecCost.add, Nat.add_zero]; omega⟩

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1SparseRowStep

section E1SparseGroups
namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
open SparseAt (addr)
open FtsOwn (Nd)

variable {s : MachineState} {F M : Nat} {seed : BitVec 128}

theorem rowsHead {t u : MachineState} {i : Nat} {xs : List Res}
    (low : VM_HI + 160 ≤ F) (hi : i < htN 3) (J : Rows F M s i xs t)
    (I : LeavesInv F 3 0 0x50000 M (optR none) (optR none) none (regStart s t) i (xs.map Prod.fst) u) :
    Rows F M s i xs u := by
  refine ⟨⟨I.regs,I.keep,fun _ _ => rfl,I.saved,I.tab,I.len,I.lt,I.nodes,I.opened⟩,
    fun a ha => (I.mem a (fun b hb => ha b (List.mem_cons_of_mem _ hb))).trans (J.mem a ha),?_⟩
  intro j hj
  refine slotsKeep (lt_trans hj hi) (J.slots j hj) ?_
  intro a ha hb
  have : i < 412 := hi
  unfold VM_HI at low
  apply I.mem
  simp [addr,treeW,opR,htHeight] at ha hb ⊢
  omega

def groupM (seed : BitVec 128) (g : Nat) :=
  coefsM seed 3 0 g >>= fun co => seqM (fun j => Sparse.leafM (12 * g + j) co) (grpLeaves 3 g) 0

theorem rowsGroup (C : TopCtx s F M seed) (low : VM_HI + 160 ≤ F) (g : Nat) (xs : List Res) (t : MachineState)
    (hg : 12 * g < htN 3) (J : Rows F M s (12*g) xs t) (hpc : t.pc = SG_PC_ht_tree + 0x50#64) :
    HybRun t (groupM seed g) 2604885 (fun u ys c =>
      u.pc = SG_PC_ht_tree + (if 12 * g + grpLeaves 3 g < htN 3 then 0x50#64 else 0x118#64) ∧
      Rows F M s (12 * g + grpLeaves 3 g) (xs ++ ys) u ∧ Cost c (216911+grpLeaves 3 g*219080) (12*926+13)) := by
  unfold groupM
  have hgl : grpLeaves 3 g = min 12 (htN 3 - 12 * g) := rfl
  refine (HybRun.bind_flat (m₂ := 12 * 199000) (group_head (topStill C low J.mem) g _ t hg J.inv hpc) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro t1 co c1 ⟨p1, I0, ⟨cb, hcb, h23, hco⟩, hc1⟩ _
  have I1 := rowsHead low hg J I0
  have loop := hyb_seqM_run (f := fun j => Sparse.leafM (12 * g + j) co) (n := grpLeaves 3 g) (m := 199000) (K := 219080) (B := 926)
    (I := fun j ys u => u.pc = SG_PC_ht_tree + (if j < grpLeaves 3 g then 0x84#64 else if 12 * g + j < htN 3 then 0x50#64 else 0x118#64) ∧
      Rows F M s (12 * g + j) (xs ++ ys) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) ?_
    (grpLeaves 3 g) 0 [] t1 (by omega) ⟨by rw [p1, if_pos (by omega)], by rwa [List.append_nil], h23, hco⟩
  · have hb1 : grpLeaves 3 g * 199000 ≤ 12 * 199000 := Nat.mul_le_mul_right _ (by omega)
    refine loop.conseq hb1 ?_
    rintro u ys c ⟨⟨q1, q2, _, _⟩, hc⟩ _
    rw [if_neg (by omega)] at q1
    have hb3 : grpLeaves 3 g * (926) ≤ 12 * (926) := Nat.mul_le_mul_right _ (by omega)
    exact ⟨q1, by simpa using q2, cost_mono (cost_add hc1 hc) (by omega) (by omega)⟩
  · rintro j ys u hj ⟨q1, q2, q3, q4⟩
    rw [if_pos hj] at q1
    refine (HybRun.then_steps_var27 (M := 3) (rowStep C low co cb hcb (12 * g + j) (xs ++ ys) u (by omega) q2 q1 q3 q4) ?_).conseq (by decide) (fun _ _ _ h _ => h)
    rintro v a c ⟨e1, e2, e3, e4, e5⟩ _
    rw [List.append_assoc] at e2
    by_cases hj' : j + 1 < grpLeaves 3 g
    · rw [if_pos (by omega)] at e1
      obtain ⟨w, b1, b2, b3, _, b4⟩ := trA_spec v e1 e2.inv.regs (by have := htN_bd C.hl; omega)
      rw [if_neg (by omega)] at b2
      refine ⟨3, 6, w, le_rfl, b1, fun hk hc_a _ hcy_a => ⟨⟨by rw [b2, if_pos hj'], ?_, (b3 _ (by decide)).trans e3, coef_keep (rs := []) (fun a _ => b4 a) e4 (cbuf hcb) (by simp)⟩, ?_⟩⟩
      · have nk : ∀ {a : Word} {nd : Node}, NodeAt v a nd → NodeAt w a nd := fun h => ⟨(b4 _).trans h.1, (b4 _).trans h.2.1, (b4 _).trans h.2.2⟩
        have E := e2.inv
        refine ⟨⟨E.regs.keep b3 (by decide), E.keep.trans b3 (fun _ h => h) (by decide), fun _ _ => rfl,
          fun p hp => (b4 _).trans (E.saved p hp), (b4 _).trans E.tab, E.len, E.lt, fun j hj => nk (E.nodes j hj), by simp⟩,
          fun b hb => (b4 b).trans (e2.mem b hb),?_⟩
        exact fun q hq => slotsKeep (by omega : q < htN 3) (e2.slots q hq) (fun a _ _ => b4 a)
      · have h5c := e5.1; have h5b := e5.2
        exact ⟨by simp only [ExecCost.add, Nat.add_zero]; omega, by simp only [ExecCost.add, Nat.add_zero]; omega⟩
    · refine ⟨0, 0, v, by decide, PSteps.refl _, fun hk hc_a _ hcy_a => ⟨⟨by rw [e1, if_neg hj']; rfl, e2, e3, e4⟩, ?_⟩⟩
      have h5c := e5.1; have h5b := e5.2
      exact ⟨by simp only [ExecCost.add, Nat.add_zero]; omega, by simp only [ExecCost.add, Nat.add_zero]; omega⟩

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1SparseGroups

section E1SparseLeaves
namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
open SparseAt (addr)
open FtsOwn (Nd)

variable {s : MachineState} {F M : Nat} {seed : BitVec 128}

/-- Charge the fixed call for each group and the leaf work for the remaining rows.
The last group only has four rows, so charging twelve there would exceed the budget. -/
theorem groupsRun (C : TopCtx s F M seed) (low : VM_HI + 160 ≤ F) :
    ∀ n g (xs : List Res) (t : MachineState), g+n = 35 →
      Rows F M s (min (12*g) 412) xs t →
      t.pc = SG_PC_ht_tree + (if 12*g < 412 then 0x50#64 else 0x118#64) →
      HybRun t (seqM (groupM seed) n g) (n*2604885) (fun u gs c =>
        u.pc = SG_PC_ht_tree + 0x118#64 ∧ Rows F M s 412 (xs ++ gs.flatten) u ∧
        Cost c (n*216911 + (412-12*g)*219080) (n*(12*926+13))) := by
  intro n
  induction n with
  | zero =>
    intro g xs t hn J hp
    obtain rfl : g = 35 := by omega
    refine (HybRun.ret ([] : List (List Res))).conseq (by decide) ?_
    rintro u a c ⟨rfl,rfl,rfl⟩ _
    exact ⟨hp,by rw [List.flatten_nil,List.append_nil]; exact J, by simp [Cost]⟩
  | succ n ih =>
    intro g xs t hn J hp
    have hg : 12*g < 412 := by omega
    rw [Nat.min_eq_left hg.le] at J
    rw [if_pos hg] at hp
    rw [seqM]
    refine (HybRun.bind_flat (m₂ := n*2604885) (rowsGroup C low g xs t hg J hp)
      (fun u ys c ⟨hpc,I,hc⟩ _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
    have hgl : grpLeaves 3 g = min 12 (412-12*g) := rfl
    have he : 12*g + grpLeaves 3 g = min (12*(g+1)) 412 := by omega
    rw [he] at I
    have ep : u.pc = SG_PC_ht_tree + (if 12*(g+1) < 412 then 0x50#64 else 0x118#64) := by
      rw [hpc]; change _ + (if 12*g + grpLeaves 3 g < 412 then _ else _) = _
      split_ifs <;> first | rfl | omega
    have next := (ih (g+1) (xs ++ ys) u (by omega) I ep).map (fun zs => ys :: zs)
    rw [map_eq_bind_pure_comp] at next
    refine next.conseq le_rfl ?_
    rintro v gs c' ⟨zs,⟨p,L,hc'⟩,rfl⟩ _
    exact ⟨p,by simpa using L, cost_mono (cost_add hc hc') (by omega) (by omega)⟩

theorem sparseLeaves (C : TopCtx s F M seed) (low : VM_HI + 160 ≤ F) (t : MachineState)
    (J : Rows F M s 0 [] t) (hpc : t.pc = SG_PC_ht_tree + 0x50#64) :
    HybRun t (Sparse.leavesM seed) (nGrps 3 * 2604885) (fun u xs c =>
      u.pc = SG_PC_ht_tree + 0x118#64 ∧ Rows F M s (htN 3) xs u ∧
      Cost c 97900000 (nGrps 3 * (12*(htL 3 * (htW 3 - 1) + 2 + dblN 3) + 13))) := by
  have loop := (groupsRun C low 35 0 [] t rfl J hpc).map List.flatten
  rw [map_eq_bind_pure_comp] at loop
  refine loop.conseq le_rfl ?_
  rintro u xs c ⟨gs,⟨hp,I,hc⟩,rfl⟩ _
  exact ⟨hp,by rwa [List.nil_append] at I,cost_mono hc (by decide) (by decide)⟩

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1SparseLeaves

section E1SparseTree

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

namespace TreeT

theorem rowsCache {s : MachineState} {F M : Nat} {xs : List Res} {t : MachineState}
    (J : Rows F M s (htN 3) xs t) (nds : List Node) (p : VT × VT) :
    SparseCacheAt t ⟨nds,p,xs.map Prod.snd⟩ := by
  have E : ∀ i, (xs.map Prod.snd).getD i [] = (xs.getD i ((0,[]),[])).2 := by
    intro i
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
    cases xs[i]? <;> rfl
  constructor
  · intro j hj c hc k hk
    simp only [E]
    exact (J.slots j hj c hc k hk).1
  · intro j hj c hc k hk
    simp only [E]
    exact FtsOwn.nd_iff.mpr (J.slots j hj c hc k hk).2

/-- Hybrid bridge for calling native layer-3 `ms_search` (`SgNat.ms_spec_nat`) at `SG_PC_ms_search` (`idx 222`). -/
private theorem hyb_ms_3 (g : MachineState) (nds : List Node) (tab heap : Word)
    (hpc : g.pc = SG_PC_ms_search)
    (htab : MsTabAt g tab 3) (ht8 : tab.toNat % 8 = 0) (htlo : (g.getReg .x2).toNat ≤ tab.toNat) (hthi : tab.toNat + 640 ≤ MEMORY_BYTES)
    (hh32 : heap.toNat % 32 = 0) (hhlo : 0x5000 ≤ heap.toNat) (hhhi : heap.toNat + 128 * tip0 3 ≤ MS_STATE)
    (htips : ∀ i, tip0 3 ≤ i → i < 2 * tip0 3 →
      NodeAt g (heap + BitVec.ofNat 64 (64 * i)) (msLv (htCtx 3 0 nds) (htHeight 3) i).1 ∧
      NodeAt g (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv (htCtx 3 0 nds) (htHeight 3) i).2)
    (hsp : StackMS g 144) (hvm_sp : VM_HI + 144 ≤ (g.getReg .x2).toNat)
    (ha0 : g.getReg .x10 = tab) (ha1 : g.getReg .x11 = heap) (ha2 : g.getReg .x12 = 0#64) :
    HybRun g (searchP (htCtx 3 0 nds) (htShape 3) (htHeight 3)) (42 + (msCyc 3 + (htShape 3).hard) + 18) (fun u r c =>
      Ret g u callerClob [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 3), (MS_STATE, MS_TAB_END), stk g 144] ∧
      Cost c (msCyc 3 + 60) (htShape 3).hard ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ PairAt u heap (htShape 3) p) :=
  HybRun.of_nat_sim (idx := 222) (npc := NAT_PC_ms_search) (m := msCyc 3 + (htShape 3).hard)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hsp_eq : h_nat.getReg .x2 = g.getReg .x2 := hregs .x2 (by decide)
      have htab_n := msTabAt_safe' (fun w hw => h_nat_mem_safe' hm0 hmem hw) (by omega) hthi htab
      have hms_lo : MS_STATE ≤ VM_LO := by unfold MS_STATE VM_LO; decide
      have htips_n : ∀ i, tip0 3 ≤ i → i < 2 * tip0 3 →
          NodeAt h_nat (heap + BitVec.ofNat 64 (64 * i)) (msLv (htCtx 3 0 nds) (htHeight 3) i).1 ∧
          NodeAt h_nat (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv (htCtx 3 0 nds) (htHeight 3) i).2 := fun i h1 h2 => by
        obtain ⟨g1, g2⟩ := htips i h1 h2
        refine ⟨nodeAt_safe' (fun w hw => h_nat_mem_safe' hm0 hmem hw) ?_ g1,
                nodeAt_safe' (fun w hw => h_nat_mem_safe' hm0 hmem hw) ?_ g2⟩
        · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold MS_STATE at hhhi hms_lo; unfold VM_LO at hms_lo ⊢; omega
        · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold MS_STATE at hhhi hms_lo; unfold VM_LO at hms_lo ⊢; omega
      have hrun := SgNat.ms_spec_nat h_nat (htCtx 3 0 nds) (htShape 3) (htHeight 3) 3 0 tab heap hnpc
        (.ht 3 0 nds (by decide) (by decide)) (by decide) htab_n ht8 (by rwa [hsp_eq]) hthi hh32 hhlo hhhi htips_n
        (by rwa [StackMS, hsp_eq])
        ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1) ((hregs .x12 (by decide)).trans ha2)
      refine hrun.conseq le_rfl fun h_ret r c ⟨hret, hcost, htop⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret' hret.2.1 (by decide) hs0 hs1 hs4
      have hvm := memEqOutside_vm_safe' hret.2.2 (fun rng hr => by
        have hte : MS_TAB_END = 0xdd3000 := rfl
        have hms : MS_STATE = 0x110000 := rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · left; unfold VM_LO; decide
        · left; unfold VM_LO; omega
        · left; unfold VM_LO; omega
        · right; simp only [stk, hsp_eq]; omega)
      have hret_g : Ret g (natPostGuest g h_ret) callerClob
          [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 3), (MS_STATE, MS_TAB_END), stk g 144] := by
        simpa only [stk, hsp_eq] using natPostGuest_ret' hm0 hregs hmem hret.2.1 hret.2.2
      refine ⟨hpc_ret, r8, r9, r20, hvm, fun ke hke =>
        ⟨hret_g, ⟨by simp [ExecCost.add]; have := hcost.1; omega, by simp [ExecCost.add]; exact hcost.2⟩, ?_⟩⟩
      rcases htop_eq : r with _ | p <;> rw [htop_eq] at htop
      · exact (natPostGuest_getReg_clob (by decide)).trans htop
      · exact ⟨(natPostGuest_getReg_clob (by decide)).trans htop.1,
          pairAt_safe' (fun w hw => natPostGuest_getMem_safe hw)
            (by unfold MS_STATE at hhhi hms_lo; unfold VM_LO at hms_lo ⊢; omega) (maxHT_ht 3 (by decide)) htop.2⟩

private theorem sparseSteps3 :
    25 * 20 + (nGrps 3 * 2604885 + (25 * 4 + ((42 + (msCyc 3 + (htShape 3).hard) + 18) + 25 * 13))) ≤
      trCyc3Hyb + msCyc 3 + trBl 3 := by
  have h1 : 25 * 20 + (91170975 + (25 * 4 + (42 + 18 + 25 * 13))) ≤ trCyc3Hyb := by decide
  have h2 : (htShape 3).hard ≤ trBl 3 := Nat.le_add_left _ _
  have hG : nGrps 3 * 2604885 = 91170975 := by decide
  rw [hG]
  generalize (htShape 3).hard = H at h2 ⊢
  generalize msCyc 3 = M
  generalize trCyc3Hyb = C at h1 ⊢
  generalize trBl 3 = B at h2 ⊢
  omega

theorem sparseTreeRun {s : MachineState} {F M : Nat} {tab : Word} {seed : BitVec 128}
    (C : TopCtx s F M seed) (low : VM_HI + 160 ≤ F)
    (hpc : s.pc = SG_PC_ht_tree) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 112)) (htab : MsTabAt s tab 3) (ht8 : tab.toNat % 8 = 0) (htlo : F + 112 ≤ tab.toNat)
    (hthi : tab.toNat + 640 ≤ MEMORY_BYTES) (ha0 : s.getReg .x10 = BitVec.ofNat 64 3) (ha1 : s.getReg .x11 = BitVec.ofNat 64 0)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 0x50000) (ha3 : s.getReg .x13 = optR none) (ha4 : s.getReg .x14 = optR none) (ha5 : s.getReg .x15 = BitVec.ofNat 64 M) (ha6 : s.getReg .x16 = tab) :
    HybRun s (Sparse.treeM searchP seed) (trCyc3Hyb + msCyc 3 + trBl 3) (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28), (0x50000 + 64, 0x50000 + 64 * 2 ^ htHeight 3),
        (MS_STATE, MS_TAB_END), (0xde0000,0xfcfb00), (F - 160, F + 112)] ∧
      Cost c (trCyc3Hyb + msCyc 3) (trBl 3) ∧ LeavesAt t (BitVec.ofNat 64 0x50000) 3 r.1.nds ∧
      match r.1.top with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ PairAt t (BitVec.ofNat 64 0x50000) (htShape 3) p ∧ SparseCacheAt t ⟨r.1.nds,p,r.2⟩) := by
  obtain ⟨n1, n2, n3⟩ := tree_nums C.hl
  have hF := C.Flo; have hFh := C.Fhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have h512 : 2 ^ htHeight 3 = 512 := rfl
  have hvmF : VM_HI ≤ F := by omega
  obtain ⟨t1, a1, p1, r1, m1, R1, S1, z1⟩ := trP_spec s hpc hsp C.F8 hvmF C.Fhi ha0 ha1 ha2 ha3 ha4 ha5
  have I1 : Rows F M s 0 [] t1 := by
    refine ⟨⟨R1,r1,fun _ _ => rfl,S1,z1,rfl,by simp,fun _ h => absurd h (by omega),by simp⟩,
      fun b hb => m1 b ?_,fun _ h => absurd h (by omega)⟩
    simp [topW,treeW] at hb ⊢
    omega
  have hRun : HybRun t1 (Sparse.treeM searchP seed)
      (nGrps 3 * 2604885 + (25 * 4 + ((42 + (msCyc 3 + (htShape 3).hard) + 18) + 25 * 13)))
      (fun t r c' =>
        Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28), (0x50000 + 64, 0x50000 + 64 * 2 ^ htHeight 3),
          (MS_STATE, MS_TAB_END), (0xde0000,0xfcfb00), (F - 160, F + 112)] ∧
        Cost c' (97900519 + msCyc 3) (trBl 3) ∧ LeavesAt t (BitVec.ofNat 64 0x50000) 3 r.1.nds ∧
        match r.1.top with
        | none => t.getReg .x10 = 0#64
        | some p => t.getReg .x10 = 1#64 ∧ PairAt t (BitVec.ofNat 64 0x50000) (htShape 3) p ∧ SparseCacheAt t ⟨r.1.nds,p,r.2⟩) := by
    unfold Sparse.treeM
    refine HybRun.bind_flat (m₂ := 25 * 4 + ((42 + (msCyc 3 + (htShape 3).hard) + 18) + 25 * 13))
      (sparseLeaves C low t1 I1 p1) ?_
    rintro t2 xs c2 ⟨p2,J,hc2⟩ _
    have I2 := J.inv
    obtain ⟨t3, a3, p3, r3, m3, x10, x11, x12⟩ := trT_spec t2 p2 I2.regs C.F8 hvmF C.Fhi
    obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := cold_call_step sg_tree_c3 (htTree_cold_all 73 (by decide)) t3 p3
    have M4 : ∀ b, t4.getMem b = t2.getMem b := fun b => (m4 b).trans (m3 b)
    have R4 : RegsPreserved callerClob t2 t4 := r3.trans r4 (by decide) (by decide)
    have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r4 r (by simpa using hr)
    have sp4 : t4.getReg .x2 = BitVec.ofNat 64 F := (R4 _ (by decide)).trans I2.regs.r2
    have sp4n : (t4.getReg .x2).toNat = F := by rw [sp4, BitVec.toNat_ofNat]; unfold VM_HI at low; omega
    have hlen := I2.len
    obtain ⟨nds, hnds⟩ : ∃ nds, (xs.map Prod.fst).map Prod.fst = nds := ⟨_, rfl⟩
    have hnl : nds.length = htN 3 := by rw [← hnds, List.length_map, hlen]
    have hnt : ∀ x ∈ nds, InLeaf 3 x := by
      rw [← hnds]; intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact I2.lt y hy
    have hnd : ∀ i < htN 3, NodeAt t4 (BitVec.ofNat 64 (0x50000 + 32 * leafSlot 3 i)) (nds.getD i 0) := fun i hi => by
      have h := I2.nodes i hi
      rw [← fst_getD, hnds] at h
      exact ⟨(M4 _).trans h.1, (M4 _).trans h.2.1, (M4 _).trans h.2.2⟩
    have hHn : (BitVec.ofNat 64 0x50000).toNat = 0x50000 := rfl
    have htab4 : MsTabAt t4 tab 3 := fun i hi => by
      have hn : (tab + BitVec.ofNat 64 (8 * i)).toNat = tab.toNat + 8 * i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [M4,J.mem _ (by unfold VM_HI at low; simp [topW,treeW,opR,hn,h512]; omega)]
      exact htab i hi
    have run := hyb_ms_3 t4 nds tab (BitVec.ofNat 64 0x50000) p4 htab4 ht8 (by rw [sp4n]; omega) hthi
      (by decide) (by decide) (by decide)
      (fun i h1 h2 => by
        obtain ⟨⟨b1, b2⟩, b3, b4⟩ := tipLeaf_slot C.hl h1 h2
        have g1 := hnd _ b1
        have g2 := hnd _ b3
        rw [b2, show 32 * (2 * i) = 64 * i by omega, BitVec.ofNat_add] at g1
        rw [b4, show 32 * (2 * i + 1) = 64 * i + 32 by omega, BitVec.ofNat_add] at g2
        exact ⟨g1, g2⟩)
      ⟨by rw [sp4n]; exact hF8, by rw [sp4n]; unfold VM_HI at low; omega, by rw [sp4n]; omega⟩
      (by rw [sp4n]; omega)
      ((k4 _ (by decide)).trans (x10.trans (I2.tab.trans ha6))) ((k4 _ (by decide)).trans x11) ((k4 _ (by decide)).trans x12)
    simp only [hnds]
    have run' := run.map (fun t => ((⟨nds,(xs.map Prod.fst).map Prod.snd,t⟩ : TreeOut),xs.map Prod.snd))
    rw [map_eq_bind_pure_comp] at run'
    have hTail : HybRun t4 (searchP (htCtx 3 0 nds) (htShape 3) (htHeight 3) >>=
        pure ∘ fun t => ((⟨nds,(xs.map Prod.fst).map Prod.snd,t⟩ : TreeOut),xs.map Prod.snd))
        ((42 + (msCyc 3 + (htShape 3).hard) + 18) + 25 * 13) (fun t6 r c5 =>
        Ret s t6 callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28), (0x50000 + 64, 0x50000 + 64 * 2 ^ htHeight 3),
          (MS_STATE, MS_TAB_END), (0xde0000,0xfcfb00), (F - 160, F + 112)] ∧
        Cost (c2.add c5) (97900411 + msCyc 3) (trBl 3) ∧ LeavesAt t6 (BitVec.ofNat 64 0x50000) 3 r.1.nds ∧
        match r.1.top with
        | none => t6.getReg .x10 = 0#64
        | some p => t6.getReg .x10 = 1#64 ∧ PairAt t6 (BitVec.ofNat 64 0x50000) (htShape 3) p ∧ SparseCacheAt t6 ⟨r.1.nds,p,r.2⟩) := by
      refine HybRun.then_steps_var27 (M := 13) run' ?_
      rintro t5 r c5 ⟨top, ⟨⟨p5, r5, m5⟩, hc5, q5⟩, rfl⟩ _
      rw [hHn, stk, sp4n] at m5
      obtain ⟨t6, a6, p6, r6, m6, z2, zs⟩ := trX_spec t5 (by rw [p5, ra4]; decide) ((r5 _ (by decide)).trans sp4) C.F8 hvmF C.Fhi
      have M6 : MemEqOutside [(0x1000, 0x1060), (0x50000 + 64, 0x50000 + 64 * tip0 3), (MS_STATE, MS_TAB_END), (F - 144, F)] t2 t6 := fun b hb => by rw [m6, m5 b hb, M4]
      simp only [MS_STATE, MS_TAB_END] at M6 ⊢
      have sv : ∀ p ∈ treeSave, t6.getReg p.1 = s.getReg p.1 := fun p hp => by
        have h104 : p.2 ≤ 80 := by revert p; decide
        unfold VM_HI at low
        rw [zs p hp, ← m6, M6 _ (by rngs; natw; omega)]
        exact I2.saved p hp
      refine ⟨13, 13, t6, le_rfl, a6, fun hk hc_x _ hcy_x => ⟨⟨?_, fun r hr => ?_, fun b hb => ?_⟩, ?_, ⟨hnl, hnt, fun i hi => ?_⟩, ?_⟩⟩
      · rw [p6, sv (.x1, 0) (by decide)]
      · by_cases h2 : r = .x2
        · rw [h2, z2, hsp]
        by_cases hs : r ∈ treeSave.map Prod.fst
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
          exact sv p hp
        · have h1 : ∀ r ∈ treeAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ treeSave.map Prod.fst := by decide
          have hA : r ∉ treeAll := fun h => (h1 r h).elim hr (fun h => h.elim h2 hs)
          rw [r6 r (by simp only [List.mem_cons, not_or]; exact ⟨h2, hs⟩), r5 r hr, R4 r hr, I2.keep r hA]; rfl
      · simp [h512] at hb
        rw [M6 b (by simp; omega), J.mem b (by simp [topW,treeW,opR,h512]; omega)]
      · exact cost_mono (cost_add hc2 (cost_add hc5 (⟨by clear * - hcy_x; simp; omega, le_rfl⟩ : Cost ⟨hk, hc_x, 0, 0⟩ 351 0)))
          (by clear * -; omega) (by clear * -; exact le_rfl)
      · have hb := leafSlot_bd C.hl hi
        have hb2 := leafSlot_tip C.hl hi
        have h := I2.nodes i hi
        rw [← fst_getD, hnds] at h
        rw [← BitVec.ofNat_add, show 2 ^ (htHeight 3 - shallow 3 i) + leafIdx 3 i = leafSlot 3 i from rfl]
        unfold VM_HI at low
        refine h.of_memEqOutside M6 ?_ ?_ ?_ <;> rngs <;> natw <;> omega
      · have x6 : t6.getReg .x10 = t5.getReg .x10 := r6 _ (by decide)
        cases top with
        | none => exact x6.trans q5
        | some p =>
          refine ⟨x6.trans q5.1,q5.2.congr m6,(rowsCache J nds p).frame ?_⟩
          intro b hb
          unfold VM_HI at low
          exact M6 b (by simp; omega)
    refine hybPre (a3.trans a4) hTail fun t6 r ca cb _ hca hba _ ⟨q1, q2, q3⟩ => ⟨q1, ?_, q3⟩
    have h2c := q2.1; have h2b := q2.2
    refine ⟨?_, ?_⟩
    · simp only [ExecCost.add, hba, Nat.zero_add] at h2c ⊢
      clear * - h2c hca
      have : ORACLE_QUERY_RISCV_CYCLES * (c2.blocks + cb.blocks) =
          ORACLE_QUERY_RISCV_CYCLES * c2.blocks + ORACLE_QUERY_RISCV_CYCLES * cb.blocks := by ring
      omega
    · simp only [ExecCost.add, hba, Nat.zero_add] at h2b ⊢; exact h2b
  refine (hybPre a1 hRun fun t r c0 c' _ hc0 hbl0 _ ⟨h1, h2, h3⟩ => ?_).conseq sparseSteps3 (fun _ _ _ h _ => h)
  refine ⟨h1, ?_, h3⟩
  have h2c := h2.1; have h2b := h2.2
  refine ⟨?_, ?_⟩
  · simp only [ExecCost.add, hbl0, Nat.zero_add]; clear * - h2c hc0; unfold trCyc3Hyb; omega
  · simp only [ExecCost.add, hbl0, Nat.zero_add]; exact h2b

end TreeT

def SparseTreeSpecHyb : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (m tab : Word), s.pc = SG_PC_ht_tree →
    MetaAt s m 3 → m.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ m.toNat → m.toNat + 128 ≤ MEMORY_BYTES →
    MsTabAt s tab 3 → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES →
    SkSeedInMem s seed → s.getReg .x2 = BitVec.ofNat 64 RO_R0 →
    s.getReg .x10 = 3#64 → s.getReg .x11 = 0#64 → s.getReg .x12 = ADDR_L3_HEAP →
    s.getReg .x13 = optR none → s.getReg .x14 = optR none → s.getReg .x15 = m → s.getReg .x16 = tab →
    HybRun s (Sparse.treeM searchP seed) (trCyc3Hyb + msCyc 3 + trBl 3) (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28),
        (0x50040, 0x58000), (MS_STATE, MS_TAB_END), (0xde0000, 0xfcfb00), stk s 272] ∧
      Cost c (trCyc3Hyb + msCyc 3) (trBl 3) ∧ LeavesAt t ADDR_L3_HEAP 3 r.1.nds ∧
      match r.1.top with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_L3_HEAP (htShape 3) p ∧ SparseCacheAt t ⟨r.1.nds, p, r.2⟩)

/-- Top tree construction (hybrid guest VM on `emuSignImage`), including all the checkpoint rows for later openings. -/
theorem sparseTree_hyb : SparseTreeSpecHyb := by
  intro s seed m tab hpc hm hm8 hmlo hmhi htab ht8 htlo hthi hseed hsp ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have hl : 3 < 4 := by decide
  have hs : (s.getReg .x2).toNat = RO_R0 := by rw [hsp]; rfl
  have hs8 : (s.getReg .x2).toNat % 8 = 0 := by rw [hs]; decide
  have hslo : VM_HI + 272 ≤ (s.getReg .x2).toNat := by rw [hs]; unfold VM_HI RO_R0; decide
  have hmb : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 112 := ⟨(s.getReg .x2).toNat - 112, by unfold VM_HI at hslo; omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 112) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hMe : BitVec.ofNat 64 m.toNat = m := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hng : ∀ i < 1000, BitVec.ofNat 64 i ≠ optR none := fun i hi e => by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, show (optR none).toNat = 18446744073709551615 from rfl] at this
    omega
  have C : TreeT.TopCtx s F m.toNat seed := by
    refine ⟨hl,by omega,by unfold VM_HI at hslo; omega,by omega,hm8,by omega,hmhi,Or.inl rfl,?_,hseed,by simp,by simp,?_,fun i hi => ?_,fun g hg => ?_,fun i hi => ?_⟩
    · rw [← hMe] at hm
      exact ⟨(congrArg s.getMem (BitVec.add_zero _).symm).trans (hm.get hl (i := 0) (by decide)), hm.get hl (i := 1) (by decide), hm.get hl (i := 3) (by decide),
        hm.get hl (i := 4) (by decide), hm.get hl (i := 13) (by decide), hm.get hl (i := 14) (by decide)⟩
    · intro c
      rw [List.getD_eq_default _ _ (by simp)]
      decide
    · exact ⟨fun h => absurd h (hng i hi),by rintro ⟨p,h,_⟩; cases h⟩
    · refine ⟨fun h => ?_,by rintro ⟨p,h,_⟩; cases h⟩
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat,show (rv64_divu (optR none) 12#64).toNat = 1537228672809129301 from rfl] at this
      omega
    · exact ⟨fun h => absurd h (hng i hi),by rintro ⟨⟩⟩
  have run := TreeT.sparseTreeRun C (by omega) hpc hx2 htab ht8 (by omega) hthi ha0 ha1 ha2 ha3 ha4 (ha5.trans hMe.symm) ha6
  refine run.conseq le_rfl ?_
  rintro t r c ⟨h1,h2⟩ _
  refine ⟨?_,h2⟩
  rw [stk,hF,show F + 112 - 272 = F - 160 by omega]
  exact h1

end ShrincsGolfCandidate.S2769.Machine

end E1SparseTree
