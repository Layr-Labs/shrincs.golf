import ShrincsGolfCandidate.Match.Machine.HtOpenFrame
import ShrincsGolfCandidate.Match.Machine.HtSign
import ShrincsGolfCandidate.Match.Machine.SignTopInv
import ShrincsGolfCandidate.Match.Machine.PackStub
import ShrincsGolfCandidate.Match.Machine.Pack

set_option Elab.async false

section FoldHtOpenProof
namespace ShrincsGolfCandidate.S2769.Machine.Open3
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SgVm
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.SgNatWrap
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2795.Machine
variable {s u v : MachineState} {lf i d : Nat} {t3 : Scheme.Top}

theorem Saved.frame {F : Nat} {rs : List (Nat × Nat)} (h : Saved s F u) (lo : 0xfcfb00 ≤ F)
    (hi : F + 48 ≤ 2^24) (m : MemEqOutside rs u v) (out : ∀ z ∈ rs, z.2 ≤ 0x38d0) : Saved s F v := by
  have keep : ∀ n, F ≤ n → n < F+48 → v.getMem (W n) = u.getMem (W n) :=
    fun n a b => mem_nat m (by omega) fun z hz => by have := out z hz; omega
  exact ⟨(keep _ le_rfl (by omega)).trans h.ra,(keep _ (by omega) (by omega)).trans h.r8,
    (keep _ (by omega) (by omega)).trans h.r9,(keep _ (by omega) (by omega)).trans h.r18,
    (keep _ (by omega) (by omega)).trans h.r19,(keep _ (by omega) (by omega)).trans h.r24⟩

/-- Cold guest `ht_open3` (ours: guest open loop + native `run_fold`), as 898's `SparseOpenSpec`. -/
theorem open_run : HtS.SparseOpenSpec := by
  intro s t3 lf ds hp hl cache hd wd stack lo x10 x11
  unfold VM_HI at lo
  obtain ⟨al,_,hi⟩ := stack
  change (s.getReg .x2).toNat ≤ 2^24 at hi
  obtain ⟨F,sp⟩ : ∃ F, (s.getReg .x2).toNat = F+48 := ⟨(s.getReg .x2).toNat-48,by omega⟩
  have h2 : s.getReg .x2 = W (F+48) := by rw [← sp,W,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have low : 0xfcfb00 ≤ F := by omega
  have high : F+48 ≤ 2^24 := by omega
  obtain ⟨t,a,p,t2,t19,saved,f⟩ := pushRun hp (by omega) high (by omega) h2
  obtain ⟨u,b,q,u8,u9,u18,u24,pad,g⟩ := initRun p ((f.1 .x10 (by decide)).trans x10)
  have ws := HtS.wdigs_frame g.2 (HtS.wdigs_frame f.2 wd (by decide) (by simp; omega)) (by decide) (by decide)
  have cu : SparseCacheAt u t3 := cache.frame fun y hy => (g.2 y (by simp; omega)).trans (f.2 y (by simp; omega))
  have run := loopRun cu hl ws hd q u8 u9 u18 ((g.1 _ (by decide)).trans (t19.trans x11)) u24 pad
  have su := saved.frame low high g.2 (by decide)
  refine (GuestRun.andThen (c := 8) (Q := fun v xs =>
    Ret s v callerClob (loopR ++ [stk s 160]) ∧ ∀ i < htL 3, Nd v (dest i) (xs.getD i 0))
    (GuestRun.steps (a.trans b) (by decide) run) ?_).mono (by unfold HtS.OPEN_K; decide) (by decide) ?_
  · rintro w xs ⟨_,h⟩
    have sw := su.frame low high h.fr.2 (by decide)
    obtain ⟨v,z,pv,rest,y⟩ := popRun h.hp (by omega) high (by omega)
      ((h.fr.1 _ (by decide)).trans ((g.1 _ (by decide)).trans t2)) sw h2
    refine ⟨v,8,le_rfl,z,⟨pv,?_,?_⟩,fun i hi => (h.out i hi).frame y.2
      (by change i < 22 at hi; rw [destEq]; omega) (by simp)⟩
    · intro r hr
      by_cases hmem : r ∈ popC
      · exact rest r hmem
      have dis : r ∉ [.x2,.x19] ∧ r ∉ initC ∧ r ∉ loopC :=
        by cases r <;> first | exact of_decide_eq_true rfl | exact absurd (by decide) hr | exact absurd (by decide) hmem
      have hx : r ∉ .x5 :: popC := by
        intro hy
        exact (List.mem_cons.mp hy).elim (fun h => hr (by rw [h]; decide)) hmem
      rw [y.1 r hx,h.fr.1 r dis.2.2,g.1 r dis.2.1,f.1 r dis.1]
    · intro x hx
      simp only [loopR,List.cons_append,List.nil_append,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true,stk,sp] at hx
      rw [y.2 x (by simp),h.fr.2 x (by simp [loopR]; omega),g.2 x (by simp; omega),f.2 x (by simp; omega)]
  · rintro v xs ⟨ret,out⟩
    exact ⟨ret,fun i hi => nd_iff.mpr (out i hi)⟩

end ShrincsGolfCandidate.S2769.Machine.Open3
end FoldHtOpenProof

/-! The descending pass retains the registers of each selected leaf in the
attempt scratch area. The ascending pass consumes them in signature order.
The pointer at offset 40 is filled by the next lower selection, or by F. -/
namespace ShrincsGolfCandidate.S2769.Machine.HtS.Reopen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open Deferred (W Digits src dst stop)
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.Open3 (GuestRun GuestRun.steps GuestRun.done GuestRun.map' GuestRun.bind')
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

theorem installedPath : CodeAt signImage SG_PC_hs_path pathCode := codeAt_SG_hs_path
theorem installedLayer : Deferred.LayerImage := CodeAt.sub codeAt_SG_ht_sign 214 9 (by decide)
theorem installedCopy : CodeAt signImage Deferred.pc Deferred.copyCode := codeAt_SG_active
theorem installedHit : Hit.HitImage := codeAt_SG_hit
theorem installedFresh : TR.FreshImage := CodeAt.sub codeAt_SG_ht_sign 105 17 (by decide)
theorem installedOffer : Offer.OfferImage := CodeAt.sub codeAt_SG_hs_pre0 31 24 (by decide)

abbrev argsCode := hsC 153 49
abbrev nextCode := hsC 223 7
theorem argImage : CodeAt signImage (hsP 153) argsCode := CodeAt.sub codeAt_SG_ht_sign 153 49 (by decide)
theorem nextImage : CodeAt signImage (hsP 223) nextCode := CodeAt.sub codeAt_SG_ht_sign 223 7 (by decide)
theorem activeLeaf : ActiveLeafSpec := HtS.activeLeaf

abbrev row (l : Nat) := 0x740300 + 64*l
abbrev entry (l : Nat) := hsP (153 + 9*l)

structure Saved (s : MachineState) (p : HTPos) (l H a : Nat) : Prop where
  tree : s.getMem (W (row l + 0)) = W (htTree l p.nat)
  leaf : s.getMem (W (row l + 8)) = W (p.leafAt l)
  idx : s.getMem (W (row l + 16)) = W (lfN l (p.leafAt l))
  heap : s.getMem (W (row l + 24)) = W H
  rowPtr : s.getMem (W (row l + 32)) = W (RODATA_LO + 128*l)
  args : s.getMem (W (row l + 40)) = W a
  layer : s.getMem (W (row l + 48)) = W l

abbrev cut (i n : Nat) := (argsCode.drop (i-153)).take n
shrincs_block zero := symRun {} (cut 153 9) (hsP 153) 60
shrincs_block one := symRun {} (cut 162 9) (hsP 162) 60
shrincs_block two := symRun {} (cut 171 8) (hsP 171) 60
shrincs_block common := symRun {} (cut 179 8) (hsP 179) 60
shrincs_block test0 := symRun {} (nextCode.take 1) (hsP 223) 60
shrincs_block test1 := symRun {} ((nextCode.drop 1).take 2) (hsP 224) 60
shrincs_block init := symRun {} (nextCode.drop 3) (hsP 226) 60
shrincs_block top := symRun {} (cut 187 9) (hsP 187) 60
shrincs_block move := symRun {} (cut 196 5) (hsP 196) 60
shrincs_block done := symRun {} (cut 201 1) (hsP 201) 60

variable {s t : MachineState} {p : HTPos} {F l H a : Nat}
section

theorem setup (hl : l < 3) (hp : s.pc = entry l) :
    ∃ t k, k ≤ 9 ∧ ColdSteps s k k t ∧ t.pc = hsP 179 ∧
      t.getReg .x5 = W (row l) ∧ t.getReg .x11 = W (src l 0) ∧
      t.getReg .x12 = W (dst l 0) ∧ t.getReg .x13 = W (32*htW l) ∧
      t.getReg .x14 = W (stop l) ∧ RegsPreserved callerClob s t ∧
      ∀ b, t.getMem b = s.getMem b := by
  interval_cases l
  · exact ⟨_,9,le_rfl,symRun_cold_sound zero (CodeAt.sub argImage 0 9 (by decide)) s hp trivial,
      rfl,rfl,rfl,rfl,rfl,rfl,SymState.regsPreserved rfl _ _,SymState.memEq_of_nil rfl _ _⟩
  · exact ⟨_,9,le_rfl,symRun_cold_sound one (CodeAt.sub argImage 9 9 (by decide)) s hp trivial,
      rfl,rfl,rfl,rfl,rfl,rfl,SymState.regsPreserved rfl _ _,SymState.memEq_of_nil rfl _ _⟩
  · exact ⟨_,8,by decide,symRun_cold_sound two (CodeAt.sub argImage 18 8 (by decide)) s hp trivial,
      rfl,rfl,rfl,rfl,rfl,rfl,SymState.regsPreserved rfl _ _,SymState.memEq_of_nil rfl _ _⟩

theorem prepare (hl : l < 3) (hp : s.pc = entry l) (sp : s.getReg .x2 = W F)
    (h : Saved s p l H a) :
    ∃ t k, k ≤ 17 ∧ ColdSteps s k k t ∧ t.pc = hsP 214 ∧ LR t F l l H p ∧
      t.getReg .x10 = W a ∧ t.getReg .x11 = W (src l 0) ∧ t.getReg .x12 = W (dst l 0) ∧
      t.getReg .x13 = W (32*htW l) ∧ t.getReg .x14 = W (stop l) ∧
      RegsPreserved allClob s t ∧ ∀ b, t.getMem b = s.getMem b := by
  obtain ⟨u,k,hk,z,pu,x5,x11,x12,x13,x14,r,m⟩ := setup hl hp
  have align : row l % 8 = 0 := by unfold row; omega
  have bound : row l + 56 ≤ 0xfd0000 := by unfold row; omega
  refine ⟨_,k+8,by omega,z.trans (symRun_cold_sound common (CodeAt.sub argImage 26 8 (by decide)) u pu ?_),
    rfl,⟨(r _ (by decide)).trans sp,?_,?_,?_,?_,?_,?_⟩,?_,x11,x12,x13,x14,
    r.trans (SymState.regsPreserved (clob := allClob) rfl _ _) (by decide) (fun _ h => h),m⟩
  · ev [common.res,x5,W]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> exact accS0 (by omega) (by omega)
  all_goals ev [common.res,x5,W,m]
  all_goals first | exact h.layer | exact h.tree | exact h.leaf | exact h.idx | exact h.heap | exact h.rowPtr | exact h.args


abbrev follow (l : Nat) := if l = 2 then hsP 226 else entry (l+1)

theorem advance (hl : l < 3) (hp : s.pc = hsP 223) (x20 : s.getReg .x20 = W l) :
    ∃ t k, k ≤ 3 ∧ ColdSteps s k k t ∧ t.pc = follow l ∧
      RegsPreserved callerClob s t ∧ ∀ b, t.getMem b = s.getMem b := by
  have z := symRun_cold_sound test0 (CodeAt.sub nextImage 0 1 (by decide)) s hp trivial
  have h : (test0.res.toState s).pc = (if l = 0 then entry 1 else hsP 224) := by
    interval_cases l <;> ev [test0.res,x20] <;> rfl
  by_cases e : l = 0
  · subst l
    exact ⟨_,1,by decide,z,h,SymState.regsPreserved rfl _ _,SymState.memEq_of_nil rfl _ _⟩
  rw [if_neg e] at h
  have z' := symRun_cold_sound test1 (CodeAt.sub nextImage 1 2 (by decide)) _ h trivial
  refine ⟨_,3,le_rfl,z.trans z',?_,?_,fun _ => rfl⟩
  · interval_cases l
    · contradiction
    all_goals ev [test1.res,test0.res,x20]; rfl
  · exact RegsPreserved.trans (SymState.regsPreserved (clob := []) rfl _ _)
      (SymState.regsPreserved (clob := [.x5]) rfl _ _) (by decide) (by decide)

theorem top_init (hp : s.pc = hsP 226) (sp : s.getReg .x2 = W F)
    (h : Saved s p 3 (topH 3) a) :
    ∃ t, ColdSteps s 13 13 t ∧ t.pc = hsP 196 ∧ LR t F 3 4 (topH 3) p ∧
      t.getReg .x10 = W a ∧ t.getReg .x6 = W 0x1260 ∧ t.getReg .x7 = W 0x1310 ∧
      t.getMem (W 0x1088) = 0#64 ∧ RegsPreserved allClob s t ∧
      MemEqOutside [(0x1088,0x1090)] s t := by
  have z := symRun_cold_sound init (CodeAt.sub nextImage 3 4 (by decide)) s hp (by ev [init.res])
  have pc : (init.res.toState s).pc = hsP 187 := rfl
  have m : MemEqOutside [(0x1088,0x1090)] s (init.res.toState s) := by
    refine memOne (by decide) fun b hb => ?_
    ev [init.res]
    exact if_neg (hb 0x1088 (by decide) (by decide))
  have r : RegsPreserved callerClob s (init.res.toState s) := SymState.regsPreserved rfl _ _
  have y := symRun_cold_sound top (CodeAt.sub argImage 34 9 (by decide)) _ pc (by ev [top.res])
  refine ⟨_,z.trans y,rfl,⟨sp,rfl,?_,?_,?_,?_,?_⟩,?_,rfl,rfl,?_,
    r.trans (SymState.regsPreserved (clob := allClob) rfl _ _) (by decide) (fun _ h => h),m⟩
  · exact h.tree
  · exact h.leaf
  · exact h.idx
  · exact h.heap
  · exact h.rowPtr
  · exact h.args
  · rfl

abbrev buf (i : Nat) := 0x1260+8*i

theorem put {b d : Nat} {v : Word} (hp : s.pc = hsP 196)
    (x10 : s.getReg .x10 = W b) (x6 : s.getReg .x6 = W d) (x7 : s.getReg .x7 = W 0x1310)
    (ha : b%8 = 0) (hb : b+8 ≤ 0xfd0000) (hd : d%8 = 0) (he : d+8 ≤ 0x1310)
    (get : s.getMem (W b) = v) :
    ∃ t, ColdSteps s 5 5 t ∧ t.pc = (if d+8 = 0x1310 then hsP 201 else hsP 196) ∧
      t.getReg .x10 = W (b+8) ∧ t.getReg .x6 = W (d+8) ∧ t.getReg .x7 = W 0x1310 ∧
      t.getMem (W d) = v ∧ RegsPreserved callerClob s t ∧ MemEqOutside [(d,d+8)] s t := by
  refine ⟨_,symRun_cold_sound move (CodeAt.sub argImage 43 5 (by decide)) s hp ?_,?_,?_,?_,x7,?_,
    SymState.regsPreserved rfl _ _,memOne (by omega) fun y hy => ?_⟩
  · ev [move.res,x6,x10,W,Nat.add_zero]
    exact ⟨accS0 hd (by omega),accS0 ha (by omega)⟩
  · ev [move.res,x6,x7,W,bne_iff_ne]
    by_cases h : d+8 = 0x1310
    · rw [if_pos h,if_neg (by rw [h]; simp)]
    · rw [if_neg h,if_pos (ofNat_ne (by omega) (by decide) h)]
  · ev [move.res,x10,W]
  · ev [move.res,x6,W]
  · ev [move.res,x6,x10,W,Nat.add_zero]
    exact get
  · ev [move.res,x6,W,Nat.add_zero]
    rw [if_neg (hy d le_rfl (by omega))]

theorem copy {ds : List Nat} {i : Nat} (n : Nat) (len : i+n+1 = 22)
    (hp : s.pc = hsP 196) (x10 : s.getReg .x10 = W (a+8*i))
    (x6 : s.getReg .x6 = W (buf i)) (x7 : s.getReg .x7 = W 0x1310)
    (al : a % 8 = 0) (lo : 0x800000 ≤ a) (hi : a+176 ≤ 0xde0000)
    (get : ∀ j < 22, s.getMem (W (a+8*j)) = W (ds.getD j 0)) :
    ∃ t, ColdSteps s (5*(n+1)) (5*(n+1)) t ∧ t.pc = hsP 201 ∧
      RegsPreserved callerClob s t ∧ MemEqOutside [(buf i,0x1310)] s t ∧
      ∀ j, i ≤ j → j < 22 → t.getMem (W (buf j)) = W (ds.getD j 0) := by
  unfold buf at *
  induction n generalizing i s
  all_goals
    obtain ⟨u,z,pu,u10,u6,u7,set,r,m⟩ := put hp x10 x6 x7 (by omega) (by omega)
      (by omega) (by omega) (get i (by omega))
  case zero =>
    rw [if_pos (by omega)] at pu
    exact ⟨u,z,pu,r,m.mono (fun b hb => by rngat hb; omega),fun j hj h => by
      obtain rfl : j = i := by omega
      exact set⟩
  case succ n ih =>
    rw [if_neg (by omega)] at pu
    have read : ∀ j < 22, u.getMem (W (a+8*j)) = W (ds.getD j 0) := fun j hj =>
      (fr m (by omega) (by rng; omega)).trans (get j hj)
    obtain ⟨v,y,pv,rv,mv,out⟩ := ih (i := i+1) (by omega) pu
      (by rw [u10]; congr 1) (by rw [u6]; congr 1) u7 read
    refine ⟨v,(z.trans y).of_eq (by omega) (by omega),pv,r.trans rv (fun _ h => h)
      (fun _ h => h),fun b hb => ?_,fun j hj h => ?_⟩
    · rngat hb
      rw [mv b (by rng; omega),m b (by rng; omega)]
    · rcases Nat.eq_or_lt_of_le hj with rfl | lt
      · exact (fr mv (by omega) (by rng; omega)).trans set
      · exact out j lt h

abbrev liftR := [(0x1088,0x1090),(0x1260,0x1310)]

/-- The sparse resume code reads the ordinary WOTS buffer. Restore the word
from the winning record of layer two, including when it was a cache hit. -/
theorem restore {ds : List Nat} (hp : s.pc = hsP 226) (sp : s.getReg .x2 = W F)
    (h : Saved s p 3 (topH 3) a) (digits : Digits s a 3 ds) (lo : 0x800000 ≤ a)
    (len : ds.length = htL 3) :
    ∃ t, ColdSteps s 124 124 t ∧ t.pc = hsP 231 ∧ LR t F 3 4 (topH 3) p ∧
      Got t 3 0 ds ∧ RegsPreserved allClob s t ∧ MemEqOutside liftR s t := by
  obtain ⟨u,z,pu,lr,x10,x6,x7,ctr,r,m⟩ := top_init hp sp h
  have hi : a+176 ≤ 0xde0000 := by have := digits.loc; omega
  have get : ∀ j < 22, u.getMem (W (a+8*j)) = W (ds.getD j 0) := fun j hj =>
    (fr m (by omega) (by rng; omega)).trans (digits.mem j hj).2
  obtain ⟨v,y,pv,rv,mv,out⟩ := copy (ds := ds) (i := 0) 21 rfl pu x10 x6 x7 digits.al lo hi get
  have last := symRun_cold_sound done (CodeAt.sub argImage 48 1 (by decide)) _ pv trivial
  have cv : v.getMem (W 0x1088) = 0#64 := (fr mv (by decide) (by decide)).trans ctr
  have got : Got v 3 0 ds := by
    refine ⟨cv,fun j hj => ?_,fun j => ?_⟩
    · rw [show ADDR_WOTS_DIGS = W 0x1260 from rfl,W,bv_ofNat_add]
      exact out j (Nat.zero_le _) hj
    · by_cases hj : j < htL 3
      · exact (digits.mem j hj).1
      · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
        decide
  have rr : RegsPreserved [] v (done.res.toState v) := SymState.regsPreserved rfl _ _
  have rv2 := rv.trans rr (c := callerClob) (fun _ h => h) (by decide)
  exact ⟨_,(z.trans y).trans last,rfl,lr.keep (rv2.mono (by decide)),⟨got.ctr,got.wd,got.lt⟩,r.trans rv2 (fun _ h => h) (by decide),
    fun b hb => (mv b (by unfold liftR at hb; unfold buf; rngat hb; omega)).trans
      (m b (by unfold liftR at hb; rngat hb; omega))⟩
end

/-- All the data left by descent for a lower opening. -/
structure Pending (s : MachineState) (p : HTPos) (l : Nat) (w : Selected) (xs : Active)
    (ds : List Nat) (H a : Nat) : Prop where
  saved : Saved s p l H a
  align : H % 8 = 0
  low : 0x800000 ≤ H
  high : H ≤ 0xde0000
  pair : PairAt s (W H) (htShape l) w.pair
  active : ActiveAt s l xs
  digits : Digits s a l ds
  carry : W2At s (ADDR_CARRY + W (16*(l+1))) (auth0Strip l (sibling p l w.pair)).1

structure Crown (s : MachineState) (p : HTPos) (t3 : Scheme.Top) (ds : List Nat) (a : Nat) : Prop where
  saved : Saved s p 3 (topH 3) a
  digits : Digits s a 3 ds
  low : 0x800000 ≤ a
  len : ds.length = htL 3
  carry : W2At s (ADDR_CARRY + W (16*(3+1))) (auth0Strip 3 (sibling p 3 t3.pair)).1

variable {w : Selected} {xs : Active} {ds : List Nat} {t3 : Scheme.Top} {seed : BitVec 128}
theorem lower (hF : Fr F) (hl : l < 3)
    (hp : s.pc = entry l) (sp : s.getReg .x2 = W F) (pt : PT s F (laySlot p l))
    (h : Pending s p l w xs ds H a) :
    ∃ t k, k ≤ 446 ∧ ColdSteps s k k t ∧ t.pc = follow l ∧
      RegsPreserved allClob s t ∧ MemEqOutside (Deferred.layerR p l F) s t ∧
      LayerInMem t p l (openLayer p l w xs ds) ∧ PT t F (laySlot p (l+1)) := by
  obtain ⟨u,k,hk,z,pu,lr,x10,x11,x12,x13,x14,r,m⟩ := prepare hl hp sp h.saved
  have E : MemEqOutside [] s u := fun b _ => m b
  have act := TreeT.Live.preserve hl h.active (fun b _ _ => m b)
  have bd : 64 * 2 ^ htHeight l ≤ 0x10000 := by interval_cases l <;> decide
  have := h.high
  have pair := pair_frame (by omega) (by omega) h.pair E (by simp)
  have di : Digits u a l ds := ⟨h.digits.al,h.digits.loc,fun i hi =>
    ⟨(h.digits.mem i hi).1,(m _).trans (h.digits.mem i hi).2⟩⟩
  have car := w2_frame (by omega) E h.carry (by simp)
  have pt' : PT u F (laySlot p l) := (m _).trans pt
  obtain ⟨v,j,hj,y,pv,rv,mv,o,q⟩ := Deferred.layer_run installedLayer installedCopy installedPath (win := w)
    hF hl h.align (by have := h.low; omega) h.high pu lr pt' x10 x11 x12 x13 x14 di act pair car
  obtain ⟨t,n,hn,b,pb,rt,mt⟩ := advance hl pv ((rv _ (by decide)).trans lr.x20)
  exact ⟨t,_,by omega,(z.trans y).trans b,pb,(r.trans rv (c := allClob) (fun _ h => h) (by decide)).trans rt
    (fun _ h => h) (by decide),fun a ha => (mt a).trans ((mv a ha).trans (m a)),
    lim_frame hF (by omega) o (fun a _ => mt a),(mt _).trans q⟩


/-- The lower three calls write no cached, active, digit or carry words. -/
abbrev small (F : Nat) : List (Nat × Nat) :=
  [(0x1070,0x1088),(0x1a20,0x1a38),(0x25e0,0x3540),(F+160,F+168)]

theorem small_of (hl : l < 3) (m : MemEqOutside (Deferred.layerR p l F) s t) :
    MemEqOutside (small F) s t := by
  obtain ⟨o1,o2,o3⟩ := off_nums (l := l) (by omega)
  obtain ⟨_,_,u,v,_⟩ := rgn p (l := l) (by omega)
  apply m.mono
  intro b hb
  unfold Deferred.layerR dst stop
  unfold small at hb
  rngat hb
  omega

theorem Saved.frame (hl : l < 4) (h : Saved s p l H a) (hF : Fr F)
    (m : MemEqOutside (small F) s t) : Saved t p l H a := by
  have := hF.num
  have keep : ∀ j, j ≤ 48 → t.getMem (W (row l + j)) = s.getMem (W (row l + j)) :=
    fun j hj => fr m (by unfold row; omega) (by unfold small row; rng; omega)
  exact ⟨(keep _ (by decide)).trans h.tree,(keep _ (by decide)).trans h.leaf,
    (keep _ (by decide)).trans h.idx,(keep _ (by decide)).trans h.heap,
    (keep _ (by decide)).trans h.rowPtr,(keep _ (by decide)).trans h.args,
    (keep _ (by decide)).trans h.layer⟩

theorem keepDigits {rs : List (Nat × Nat)} (hl : l < 4) (h : Digits s a l ds)
    (m : MemEqOutside rs s t) (dis : ∀ z ∈ rs, z.2 ≤ a ∨ a+176 ≤ z.1) :
    Digits t a l ds := by
  have bl : htL l ≤ 22 := by interval_cases l <;> decide
  have := h.loc
  refine ⟨h.al,h.loc,fun j hj => ⟨(h.mem j hj).1,?_⟩⟩
  exact (fr m (by omega) fun z hz => by have := dis z hz; omega).trans (h.mem j hj).2

theorem Pending.frame (hl : l < 3) (h : Pending s p l w xs ds H a) (hF : Fr F)
    (low : 0xfcfb00 ≤ F) (m : MemEqOutside (small F) s t) : Pending t p l w xs ds H a := by
  have hl4 : l < 4 := by omega
  have bd : 64 * 2 ^ htHeight l ≤ 0x10000 := by interval_cases l <;> decide
  have := h.high
  have := h.low
  unfold small at m
  refine ⟨h.saved.frame hl4 hF m,h.align,h.low,h.high,
    pair_frame hl4 (by omega) h.pair m (by rng; omega),
    TreeT.Live.preserve hl h.active (fun b b1 b2 => m b ?_),
    keepDigits hl4 h.digits m (by have := h.digits.loc; rng; omega),
    w2_frame hl4 m h.carry (by rng; omega)⟩
  have := TreeT.Live.bounds hl
  rng; omega

theorem Crown.frame (h : Crown s p t3 ds a) (hF : Fr F) (low : 0xfcfb00 ≤ F)
    (m : MemEqOutside (small F) s t) : Crown t p t3 ds a := by
  unfold small at m
  exact ⟨h.saved.frame (by decide) hF m,
    keepDigits (by decide) h.digits m (by have := h.digits.loc; rng; omega),
    h.low,h.len,w2_frame (by decide) m h.carry (by rng; omega)⟩

/-- Only the later path and chain slots, and no part of the F output. -/
def writes (p : HTPos) (l F : Nat) : List (Nat × Nat) :=
  [(0x1000,0x1060),(0x1070+8*l,0x1090),(0x1260,0x1310),(0x1600,0x1780),
   (0x1a20+8*l,0x1a40),(slotA (1+htChainOff l),slotA 133),(mnodeA (laySlot p l),mnodeA 37),
   (0x3600,0x38d0),(0x4000,0x41a0),(0x6000,0x6328),(F-304,F),(F+160,F+168)]

theorem preserve {o : LayerOut} (hl : l < 3) (hF : Fr F) (h : LayerInMem s p l o)
    (m : MemEqOutside (writes p (l+1) F) s t) : LayerInMem t p l o := by
  refine lim_frame hF (by omega) h (m.mono ?_)
  intro b hb
  unfold wL lay4 at hb
  rw [if_pos (show l+1 < 4 by omega)] at hb
  unfold writes
  rngat hb
  omega

theorem extend {u : MachineState} (hl : l < 3)
    (m : MemEqOutside (Deferred.layerR p l F) s t)
    (n : MemEqOutside (writes p (l+1) F) t u) : MemEqOutside (writes p l F) s u := by
  obtain ⟨o1,o2,o3⟩ := off_nums (l := l) (by omega)
  obtain ⟨_,_,u1,v1,v2,v3,v4,_⟩ := rgn p (l := l) (by omega)
  have nx := (pos_nums p (l := l) (by omega)).2.2.2.2.2.2.2.1 hl
  unfold writes at *
  intro b hb
  rngat hb
  rw [n b (by rw [nx]; rng; omega),m b (by unfold Deferred.layerR dst stop; rng; omega)]

theorem finishAtPack
    {gd : GoodDigest} (hF : Fr F) (lo : 0xfcfb00 + 304 ≤ F)
    (hp : s.pc = hsP 226) (sp : s.getReg .x2 = W F) (pt : PT s F (laySlot gd.pos 3))
    (env : Env s seed t3 gd) (cache : SparseCacheAt s t3) (h : Crown s gd.pos t3 ds a) :
    GuestRun s (signTopM seed t3 gd.pos ds) (UP_K + 30 * 124) 154 (fun t o =>
      t.pc = hsP 242 ∧ LayerInMem t gd.pos 3 o ∧
      RegsPreserved allClob s t ∧ MemEqOutside (writes gd.pos 3 F) s t) := by
  obtain ⟨u,z,pu,lr,got,r,m⟩ := restore hp sp h.saved h.digits h.low h.len
  have e := env.frame m (by unfold liftR; rng; unfold Free; decide)
  have b := cache.frame (t := u) fun y hy => m y (by unfold liftR; rng; omega)
  have := hF.num
  have ready : Ready u t3 gd.pos F ds :=
    ⟨got,w2_frame (by decide) m h.carry (by decide),pt.frame m (by omega) (by unfold liftR; rng; omega)⟩
  refine (GuestRun.steps z le_rfl ((untilPack installedPath Open3.open_run _ _ _ _ _ _ hF lo b pu e lr ready).mono le_rfl le_rfl ?_)).mono
    (by omega) le_rfl fun _ _ h => h
  rintro t o ⟨p1,out,rt,mt⟩
  refine ⟨p1,out,r.trans rt (fun _ x => x) (fun _ x => x),fun y hy => ?_⟩
  unfold writes at hy
  rngat hy
  rw [mt y (by unfold topR; rng; omega),m y (by unfold liftR; rng; omega)]

theorem small_trans {u : MachineState} (m : MemEqOutside (small F) s t)
    (n : MemEqOutside (small F) t u) : MemEqOutside (small F) s u :=
  fun b hb => (n b hb).trans (m b hb)

theorem keepF {gd : GoodDigest} {f : FtsOut} (hF : Fr F) (h : FtsInMem s gd f)
    (m : MemEqOutside (writes gd.pos 0 F) s t) : FtsInMem t gd f := by
  have := hF.num
  have ⟨_,_,_,hu,hd,_⟩ := pos_nums gd.pos (l := 0) (by decide)
  unfold pEnd at hd
  unfold writes at m
  have off : htChainOff 0 = 46 := rfl
  refine ⟨node_frame m h.guard (by decide) (by rng; unfold slotA mnodeA; omega),
    fun i hi => node_frame m (h.edges i hi) (by unfold slotA; omega) (by rng; unfold slotA mnodeA; omega),
    fun k hk => node_frame m (h.path k hk) (by unfold mnodeA; omega) (by rng; unfold slotA mnodeA; omega),?_⟩
  have n := h.nonce
  rw [NonceAt,non_addr] at n ⊢
  exact (fr m (by decide) (by rng; unfold slotA mnodeA; omega)).trans n

def layers (p : HTPos) (w0 w1 w2 : Selected) (a0 a1 a2 : Active) (ds : List Nat)
    (o3 : LayerOut) (l : Nat) : LayerOut :=
  [openLayer p 0 w0 a0 ds,openLayer p 1 w1 a1 w0.word,openLayer p 2 w2 a2 w1.word,o3].getD l o3

/-- Cycles from the first lower opening to the pack call (898: 91,462). -/
def RTP_K : Nat := UP_K + 30 * 124 + 30 * 3 * 446

theorem rtp_bound {i j k : Nat} (hi : i ≤ 446) (hj : j ≤ 446) (hk : k ≤ 446) :
    30 * (i + j + k) + (UP_K + 30 * 124) ≤ RTP_K := by
  unfold RTP_K; omega

set_option maxHeartbeats 850000 in
/-- Finish the four openings after F. The only remaining oracle computation
is the sparse top resume. Each lower layer consumes the preceding word. -/
theorem runToPack
    {gd : GoodDigest} {f : FtsOut} {w0 w1 w2 : Selected} {a0 a1 a2 : Active}
    {H0 H1 H2 d1 d2 d3 : Nat}
    (hF : Fr F) (lo : 0xfcfb00+304 ≤ F) (hp : s.pc = entry 0) (sp : s.getReg .x2 = W F)
    (pt : PT s F (laySlot gd.pos 0)) (env : Env s seed t3 gd) (cache : SparseCacheAt s t3)
    (hf : FtsInMem s gd f)
    (h0 : Pending s gd.pos 0 w0 a0 ds H0 0x1260)
    (h1 : Pending s gd.pos 1 w1 a1 w0.word H1 d1)
    (h2 : Pending s gd.pos 2 w2 a2 w1.word H2 d2)
    (h3 : Crown s gd.pos t3 w2.word d3) :
    GuestRun s (signTopM seed t3 gd.pos w2.word) RTP_K 154 (fun t o =>
      t.pc = hsP 242 ∧ FtsInMem t gd f ∧
      (∀ l < 4, LayerInMem t gd.pos l (layers gd.pos w0 w1 w2 a0 a1 a2 ds o l)) ∧
      RegsPreserved allClob s t ∧ MemEqOutside (writes gd.pos 0 F) s t) := by
  have low : 0xfcfb00 ≤ F := by omega
  obtain ⟨u,i,hi,z0,pu,r0,m0,o0,q0⟩ := lower hF (by decide) hp sp pt h0
  have b0 := small_of (by decide) m0
  have sp0 := (r0 .x2 (by decide)).trans sp
  obtain ⟨v,j,hj,z1,pv,r1,m1,o1,q1⟩ := lower hF (by decide) pu sp0 q0
    (h1.frame (by decide) hF low b0)
  have b1 := small_trans b0 (small_of (by decide) m1)
  have sp1 := (r1 .x2 (by decide)).trans sp0
  obtain ⟨x,k,hk,z2,px,r2,m2,o2,q2⟩ := lower hF (by decide) pv sp1 q1
    (h2.frame (by decide) hF low b1)
  have b2 := small_trans b1 (small_of (by decide) m2)
  have sp2 := (r2 .x2 (by decide)).trans sp1
  have e := env.frame b2 (by have := hF.hi; unfold small; rng; unfold Free; simp only; omega)
  have b := cache.frame (t := x) fun y hy => b2 y (by unfold small; rng; omega)
  have endRun := finishAtPack hF lo px sp2 q2 e b (h3.frame hF low b2)
  refine (GuestRun.steps ((z0.trans z1).trans z2) le_rfl (endRun.mono le_rfl le_rfl ?_)).mono
    (rtp_bound hi hj hk) le_rfl fun _ _ h => h
  rintro t o ⟨pc,o3,r3,m3⟩
  have f2 := extend (by decide) m2 m3
  have f1 := extend (by decide) m1 f2
  have f0 := extend (by decide) m0 f1
  have rr := r0.trans r1 (c := allClob) (fun _ h => h) (fun _ h => h)
  have rt := r2.trans r3 (c := allClob) (fun _ h => h) (fun _ h => h)
  refine ⟨pc,keepF hF hf f0,fun l hl => ?_,rr.trans rt (fun _ h => h) (fun _ h => h),f0⟩
  interval_cases l
  · exact preserve (by decide) hF o0 f1
  · exact preserve (by decide) hF o1 f2
  · exact preserve (by decide) hF o2 m3
  · exact o3

/-- The selected heap for a layer and the digit source for the next are
two fields of the same retry record. -/
theorem selected {i : Nat} (hl : l < 3) (hi : i ≤ REJ_CAP)
    (win : Retry.WinAt s l i (htTree l p.nat) w)
    (saved : Saved s p l (Retry.heap l i) a) (act : ActiveAt s l xs)
    (di : Digits s a l ds)
    (car : W2At s (ADDR_CARRY + W (16*(l+1))) (auth0Strip l (sibling p l w.pair)).1) :
    Pending s p l w xs ds (Retry.heap l i) a ∧
    Digits s (Retry.recordAt l i + 8) (l+1) w.word := by
  refine ⟨⟨saved,?_,?_,?_,win.pair,act,di,car⟩,Deferred.fromWin hl hi win⟩
  all_goals unfold Retry.heap Retry.base; unfold REJ_CAP at hi; split_ifs <;> omega

theorem crown {i : Nat} (hi : i ≤ REJ_CAP)
    (win : Retry.WinAt s 2 i (htTree 2 p.nat) w)
    (saved : Saved s p 3 (topH 3) (Retry.recordAt 2 i + 8))
    (car : W2At s (ADDR_CARRY + W (16*(3+1))) (auth0Strip 3 (sibling p 3 t3.pair)).1) :
    Crown s p t3 w.word (Retry.recordAt 2 i + 8) :=
  ⟨saved,Deferred.fromWin (by decide) hi win,by unfold Retry.recordAt Retry.base; omega,win.size,car⟩

/-! 898's `allowance` (against `attemptOwn`/`attemptBlocks`) is re-derived by TOP-C for the cold budgets:
`Hit.own l`, `Offer.offer_run` (`KB + 2000`), `RTP_K`. -/

end ShrincsGolfCandidate.S2769.Machine.HtS.Reopen

/-! 898's `Retry.Commit` (SG_commit, `hit_next`) is ported by HTB (`SparseCommit.lean`). -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS.Reopen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe

/-- Pack exactly the openings selected in this attempt. The upper remainder
was computed before descent, from the last sibling on the same top path. -/
theorem pack {s : MachineState} {t3 : Scheme.Top} {gd : GoodDigest} {r : MRVal}
    {f : FtsOut} {o : Nat → LayerOut}
    (pc : s.pc = SG_PC_pack_sig) (ro : RodataAt s) (dig : DigestInMem s gd)
    (sp : StackMS s 80) (vm : VM_HI + 80 ≤ (s.getReg .x2).toNat) (hi : (s.getReg .x2).toNat ≤ RO_MS)
    (r0 : s.getMem ADDR_R97 = r.extractLsb' 0 64)
    (r1 : s.getMem (ADDR_R97 + 8#64) = (r.extractLsb' 64 SALT_HI).setWidth 64)
    (carry : W2At s ADDR_CARRY (authTopStrip (topSib t3 gd.pos.lf3.val)).1)
    (hf : SgTop.FtsFine gd.pos.uLog f) (ho : ∀ l < 4, SgTop.Fine t3 gd.pos l (o l))
    (fm : FtsInMem s gd f) (lm : ∀ l < 4, LayerInMem s gd.pos l (o l)) :
    ∃ t k cyc, k ≤ 65000 ∧ cyc ≤ 65000 ∧ PkStub.PkSteps s k cyc t ∧
      Ret s t callerClob [(80,2856),(0x1800,0x1fd0),(0x3600,0x3810),stk s 80] ∧
      readBuffer t 80 S_BYTES = encodeSig (mkSig r gd.pos f o) := by
  have top : (o 3).path.getLastD 0 = topSib t3 gd.pos.lf3.val := by
    rw [(ho 3 (by decide)).top rfl]; rfl
  rw [← top] at carry
  exact PackP.packSig_pk s _ (sentNodes f o) gd pc (SgTop.sig_encodable (gd := gd) r hf ho)
    (SgTop.sent_in (gd := gd) hf ho) (fun _ => rfl) rfl ro
    (SgTop.sig_inMem hf ho r0 r1 carry fm lm) dig sp vm hi
end ShrincsGolfCandidate.S2769.Machine.HtS.Reopen
