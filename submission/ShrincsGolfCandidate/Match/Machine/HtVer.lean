-- Modified 2026-12-18 by Kasimir. Verify the 448-step clipped row and use paired middle ranks.
-- Modified 2026-12-17. Use the 144-word verifier fold from yukonautominer PR 1012 (a058aedc, submission 775fe7aa) at 0x2cdc.
-- Modified 2026-12-16. Count pairs in the verifier and share the three root calls.
-- Modified 2026-12-16 by ty-perbole. Relink the fold after mask loops and shared pair stores.
-- Modified 2026-12-16. Share verifier chain setup across both schedules and relink both loops.
-- Modified 2026-12-16. Integrate PiHiker PR 993 short verifier fold and retargeted boot with our packed signer.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
-- Modified 2026-12-16 by PiHiker. Cycle proof adapted from @hashsmasher420, PR #979, 4553fa5f66d0 (Apache-2.0).
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.Machine.HtVerRun
import ShrincsGolfCandidate.Match.Machine.VerifyTopRun
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Machine.Survive.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : PairedVerify.Item} {p : ParsedSig} {authTop : Nat}

/-! ### Folded leaf. x15 combines the three high bits separately from the step header in x24. -/

def baseHdr (l : Fin 4) (lf : Nat) : Word :=
  (BitVec.ofNat 64 l.val <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)

def finalIndex (_ : Fin 4) := 141

structure RootsAt (l : Fin 4) (lf : Nat) (ts : List Node) (s : MachineState) : Prop where
  pc : s.pc = foldPC (finalIndex l)
  addr : s.getReg .x26 = 0x1000#64
  bits : s.getReg .x15 = baseHdr l lf ||| (BitVec.ofNat 64 (hiMaskOf ts) <<< 40)
  words : ∀ i < 3, s.getMem (BitVec.ofNat 64 (0x1010 + 16*i)) = nodeLo0 (ts.getD i 0) ∧
    s.getMem (BitVec.ofNat 64 (0x1018 + 16*i)) = nodeLo1 (ts.getD i 0)

def lastWords (l : Fin 4) := (foldWords.drop (finalIndex l)).take 3

private def lastResult : Result :=
  ⟨⟨(RegFile.init.set .x6 (.bin .or (.reg .x15) (.c 256#64))).set .x10 (.reg .x26), [], []⟩,
    .c VF_PC_nonce_merge, .jump, 3, 3⟩

private theorem lastChecked (l : Fin 4) :
    symRun {} (lastWords l) (foldPC (finalIndex l)) 3 = some lastResult := by
  fin_cases l <;> rfl

theorem leaf_jump {l : Fin 4} {lf : Nat} {s : MachineState} {ts : List Node}
    (h : RootsAt l lf ts s) (hlo : lf < 1024) (hm : hiMaskOf ts < 8) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = VF_PC_nonce_merge ∧
      RegsPreserved lfClob s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = 0x1000#64 ∧ t.getReg .x6 = packHdr0 0 KIND_WOTS_LEAF l lf 0 0 (hiMaskOf ts) := by
  have link := CodeAt.sub codeAt_fold (finalIndex l) 3 (by
    rw [foldWords_length, finalIndex])
  have st := symRun_sound (lastChecked l) link s h.pc trivial
  refine ⟨_,st,rfl,SymState.regsPreserved rfl s _,fun _ => rfl,h.addr,?_⟩
  change s.getReg .x15 ||| 256#64 = _
  rw [h.bits, ← packHdr0_wotsLeaf l lf _ (by omega) (by omega) (by omega), BitVec.or_comm _ 256#64]
  simp only [baseHdr, BitVec.or_assoc]

shrincs_block tipStep := symRun { noAlias := true } (CODE_nonce_merge.take 8) VF_PC_nonce_merge 60
shrincs_block b147 := symRun { noAlias := true } (sl 147 5) (pcv 147) 60
shrincs_block b153 := symRun { noAlias := true } (sl 153 1) (pcv 153) 60

theorem leaf_hdr (l lf m n : Nat) (hm : m < 8) (hn : n < 128) :
    packHdr0 0 KIND_WOTS_LEAF l lf 0 0 m ||| (BitVec.ofNat 64 n <<< 33) =
      packHdr0 0 KIND_WOTS_LEAF l lf 0 n m := by
  have hi (x : Nat) : packHdr0 0 KIND_WOTS_LEAF l lf 0 x m =
      packHdr0 0 KIND_WOTS_LEAF l lf 0 x 0 ||| (BitVec.ofNat 64 m <<< 40) := by
    unfold packHdr0
    rw [bv_or_shift_eq_add (k := 40) (by omega) (by decide) (by omega)]
    exact congrArg _ (by omega)
  rw [hi, hi n, BitVec.or_assoc, BitVec.or_comm (BitVec.ofNat 64 m <<< 40), ← BitVec.or_assoc, hdr_nonce _ _ _ _ _ hn]

theorem leaf_nonce (V : Env s0 gd p authTop) {s : MachineState} {l tree lf m : Nat}
    (hl : l < 4) (hm : m < 8) (hp : s.pc = VF_PC_nonce_merge) (hr : LR s0 l tree lf s)
    (fr : Fr s0 s) (v10 : s.getReg .x10 = 0x1000#64)
    (v6 : s.getReg .x6 = packHdr0 0 KIND_WOTS_LEAF l lf 0 0 m) :
    ∃ t, Steps verifyImage s 8 8 t ∧ t.pc = pcv 147 ∧ RegsPreserved lfClob s t ∧
      (∀ a, a ≠ 0x1000#64 → t.getMem a = s.getMem a) ∧ t.getReg .x10 = 0x1000#64 ∧
      t.getMem 0x1000#64 = packHdr0 0 KIND_WOTS_LEAF l lf 0 (p.non l) m := by
  have hn : p.non l < 128 := by
    unfold ParsedSig.non; rw [dif_pos (by omega)]
    exact (V.enc.2.1 ⟨l, by omega⟩).trans (mNonce_lt l hl)
  have v8 := hr.x8
  have an : (BitVec.ofNat 64 l <<< 3) + 6688#64 = BitVec.ofNat 64 (0x1a20 + 8*l) := by interval_cases l <;> rfl
  have gn := (V.get fr (0x1a20 + 8*l) (by unfold Saf; omega)).trans (V.sig.nonce l (by omega))
  have vc : CodeAt verifyImage VF_PC_nonce_merge (CODE_nonce_merge.take 8) := by
    have link := CodeAt.sub codeAt_routines 805 8 (by rw [routineWords_length]; decide)
    rw [show (routineWords.drop 805).take 8 = CODE_nonce_merge.take 8 by decide +kernel] at link
    exact link
  have st := symRun_sound tipStep vc s hp (by
    simp only [Result.obligs, tipStep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, v10, v8, BitVec.reduceToNat, Nat.reduceMod, BitVec.add_zero, an, and_true]
    exact ⟨by decide, ofNat_valid (by omega) (by omega)⟩)
  refine ⟨_,st,rfl,SymState.regsPreserved rfl s _,?_,v10,?_⟩
  · intro a ha
    simp [Result.toState, SymState.toState_getMem, tipStep.res, memEval, Addr.eval, E.eval, BinOp.eval, v10, ha]
  · simp only [Result.toState, SymState.toState_getMem, tipStep.res, memEval, Addr.eval, E.eval, BinOp.eval, v10, v6, v8, BitVec.reduceToNat, Nat.reduceMod, BitVec.add_zero, an, gn, if_true]
    exact leaf_hdr _ _ _ _ hm hn

theorem leaf_input {s : MachineState} {l tree lf n a : Nat} {ts : List Node} (hlen : ts.length = 3) (ha : a < 0x10000) (h10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (h11 : s.getReg .x11 = 64#64) (h8 : a % 8 = 0) (w0 : s.getMem (BitVec.ofNat 64 a) = packHdr0 0 KIND_WOTS_LEAF l lf 0 n (hiMaskOf ts))
    (w1 : s.getMem (BitVec.ofNat 64 (a + 8)) = BitVec.ofNat 64 tree)
    (hE : ∀ i < 3, s.getMem (BitVec.ofNat 64 (a + 16 + 16 * i)) = nodeLo0 (ts.getD i 0) ∧ s.getMem (BitVec.ofNat 64 (a + 24 + 16 * i)) = nodeLo1 (ts.getD i 0)) : hashInput s = wireFoldLeaf l tree lf n ts := by
  unfold wireFoldLeaf wireCircuit
  apply hashInput_eq_mkQuery s (BitVec.ofNat 64 a) 1 (by decide) _ h10 h11 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  intro j hj
  rw [bv_ofNat_add]
  rcases j with _ | _ | k
  · simpa [TAG_CIRCUIT] using w0
  · simpa using w1
  · simp only [show ¬(k + 2 = 0) by omega, show ¬(k + 2 = 1) by omega, ↓reduceIte, show k + 2 - 2 = k by omega]
    obtain ⟨x, y⟩ := hE (k / 2) (by omega)
    have hk : k / 2 < ts.length := by omega
    rw [List.getD_eq_getElem _ _ hk] at x y
    unfold nodesPayloadWord
    rw [List.getElem?_eq_getElem hk]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [show a + 8 * (k + 2) = a + 16 + 16 * (k / 2) by omega, x]; simp [h]
    · rw [show a + 8 * (k + 2) = a + 24 + 16 * (k / 2) by omega, y]; simp [h]

/-- The sole leaf answer is reduced directly, with no second query. -/
theorem leaf_fin {s : MachineState} {l : Nat} {a : BitVec 256} (hpc : s.pc = pcv 153) (hA : HoutAt s a) :
    ∃ t, Steps verifyImage s 14 17 t ∧ t.pc = pcv 154 ∧ NodeRegs t .x10 .x11 .x12 (leafNodeOf l a) ∧
      RegsPreserved lfClob s t ∧ MemEqOutside chRng s t := by
  have s1 := stp b153 (by decide) s hpc (by simp [Result.obligs, b153.res, Oblig.all])
  have m1 : ∀ a, (b153.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have r1 : RegsPreserved lfClob s (b153.res.toState s) := SymState.regsPreserved rfl s _
  have p1 : (b153.res.toState s).pc = VF_PC_hout_nodem := rfl
  have l1 : (b153.res.toState s).getReg .x1 = pcv 154 := rfl
  generalize b153.res.toState s = u at *
  obtain ⟨y, s3, yp, y10, y11, y12, yr, ym⟩ := houtNodeM_spec codeAt_VF_hout_nodem u p1 a ((m1 _).trans (by simpa using hA 0 (by decide)))
    ((m1 _).trans (hA 1 (by decide))) ((m1 _).trans (hA 2 (by decide)))
  exact ⟨y, s1.trans s3, by rw [yp, l1]; decide, ⟨y10,y11,y12⟩, r1.trans yr (fun _ h => h) (by decide), fun x _ => (ym x).trans (m1 x)⟩

theorem simMapBind {s : MachineState} {α β : Type} {z : OracleComp HashSpec α}
    {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (h : SimRun verifyImage s z m P) (f : α → β) :
    SimRun verifyImage s (z >>= fun x => pure (f x)) m (fun t y k => ∃ a, P t a k ∧ y = f a) := by
  have hh := h.map f
  rw [map_eq_bind_pure_comp] at hh
  exact hh

theorem roots_hash (V : Env s0 gd p authTop) (l : Fin 4) {s : MachineState} {tree lf : Nat}
    (hlo : lf < 1024) (f : Fr s0 s) (lr : LR s0 l tree lf s) (v : S54F.Table)
    (roots : RootsAt l lf ((row91 l).roots v) s) :
    SimRun verifyImage s ((row91 l).leafM (address tree lf) (p.non l) v) 31
      (fun t nd c => t.pc = pcv 154 ∧ InLeaf l nd ∧ NodeRegs t .x10 .x11 .x12 nd ∧
        RegsPreserved lfClob s t ∧ MemEqOutside chRng s t ∧ Cost c 33 1) := by
  let ts := (row91 l).roots v
  have len : ts.length = 3 := rfl
  have hm : hiMaskOf ts < 8 := by simpa [len] using hiMaskOf_lt_pow ts
  obtain ⟨u,st,pu,ru,mu,u10,u6⟩ := leaf_jump roots hlo hm
  obtain ⟨w,su,pw,rw,mw,w10,w0⟩ := leaf_nonce V l.isLt hm pu (lr.keep ru (by decide))
    (fun a ha => (mu a).trans (f a ha)) u10 u6
  have idr : ∀ r ∈ lfClob, r ∈ lfClob := fun _ h => h
  have rw' := ru.trans rw idr idr
  have w18 := (rw' .x18 (by decide)).trans lr.x18
  have sw := stp b147 (by decide) w pw (by
    simp [Result.obligs, b147.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, w10]; decide)
  let y := b147.res.toState w
  have ry : RegsPreserved lfClob w y := SymState.regsPreserved rfl w _
  have my (a : Word) (ha : a ≠ 0x1008#64) : y.getMem a = w.getMem a := by
    simp [y, Result.toState, SymState.toState_getMem, b147.res, memEval, Addr.eval, E.eval, BinOp.eval, w10, ha]
  have frame : MemEqOutside chRng s y := by
    intro a ha
    have := ha (0x1000,0x1060) (by simp)
    rw [my _ (by rintro rfl; revert this; decide),mw _ (by rintro rfl; revert this; decide),mu]
  have y1 : y.getMem 0x1008#64 = BitVec.ofNat 64 tree := by
    simp [y, Result.toState, SymState.toState_getMem, b147.res, memEval, Addr.eval, E.eval, BinOp.eval, w10, w18]
  have ys : ∀ i < 3, y.getMem (BitVec.ofNat 64 (0x1010 + 16*i)) = nodeLo0 (ts.getD i 0) ∧
      y.getMem (BitVec.ofNat 64 (0x1018 + 16*i)) = nodeLo1 (ts.getD i 0) := by
    intro i hi
    have keep (a : Nat) (ha : 0x1010 ≤ a) (hb : a < 0x1040) :
        y.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
      rw [my _ (ofNat_ne (b := 0x1008) (by omega) (by decide) (by omega)),
        mw _ (ofNat_ne (b := 0x1000) (by omega) (by decide) (by omega)),mu]
    rw [keep _ (by omega) (by omega),keep _ (by omega) (by omega)]
    exact roots.words i hi
  have yp : y.pc = pcv 152 := rfl
  have y10 : y.getReg .x10 = 0x1000#64 := w10
  have hq : hashInput y = (row91 l).finish (address tree lf) (p.non l) v := by
    have ht : BitVec.ofNat 64 (address tree lf).tree.val = BitVec.ofNat 64 tree := by
      change BitVec.ofNat 64 (tree % 2^64) = _
      exact BitVec.eq_of_toNat_eq (by simp)
    have hl : (address tree lf).leaf.val = lf := Nat.mod_eq_of_lt (by omega)
    unfold S54F.Row.finish
    rw [hl]
    exact leaf_input (a := 0x1000) len (by decide) y10 rfl (by decide)
      ((my _ (by decide)).trans w0) (y1.trans ht.symm) ys
  have hh := hash_step 152 0x1000 1 _ (by decide) rfl yp rfl y10 rfl rfl
    (by decide) (by decide) (by decide) hq rfl
  have post := SimRun.then_steps_var (M := 14) hh
    (Q := fun t a c => t.pc = pcv 154 ∧ NodeRegs t .x10 .x11 .x12 (leafNodeOf l a) ∧
      RegsPreserved lfClob y t ∧ MemEqOutside chRng y t ∧ Cost c 17 1) (by
    rintro z a c ⟨pz,hz,rz,mz,cz⟩ _
    obtain ⟨t,sz,pt,nt,rt,mt⟩ := leaf_fin (l := l) pz hz
    exact ⟨_,_,_,le_rfl,sz,pt,nt,fun r h => (rt r h).trans (rz r),
      fun x hx => (mt x hx).trans (mz x (fun r hr => hx r (by simp at hr; simp [hr]))),
      costAdd cz (costSteps _ _)⟩)
  unfold S54F.Row.leafM
  refine simPre ((st.trans su).trans sw) (simMapBind post (leafNodeOf (row91 l).layer)) ?_
  rintro t _ c ⟨a,⟨pt,nt,rt,mt,ct⟩,rfl⟩
  exact ⟨pt,inMerkle_merkleNodeOf a,nt,(rw'.trans ry idr idr).trans rt idr idr,frame.trans mt,
    costAdd (costSteps _ _) ct⟩

theorem packed_spec : PackedSpec := @Pk.run_survive

/-! ### Invariant between consecutive iterations of the chain loop -/

def chainIndex (l : Fin 4) (c : Nat) :=
  if c < (row91 l).size then 55 else 141

theorem chain_start (l : Fin 4) : foldPC (chainIndex l 0) = firstChain l := by
  fin_cases l <;> rfl

theorem chain_end (l : Fin 4) : chainIndex l (row91 l).size = finalIndex l := by
  simp [chainIndex, finalIndex]

def pairPtr (r : S54F.Row) (c : Nat) : Nat :=
  if c < r.plain then c / 2
  else if c < r.plain + 6 then r.m + (c - r.plain) / 2
  else r.m + 3

def halfBit (r : S54F.Row) (c : Nat) : Nat :=
  if c < r.plain then c % 2
  else if c < r.plain + 6 then (c - r.plain) % 2
  else 0

def lowAt (s : MachineState) (a : Nat) (x : Node) : Prop :=
  s.getMem (BitVec.ofNat 64 a) = nodeLo0 x ∧ s.getMem (BitVec.ofNat 64 (a+8)) = nodeLo1 x

def upperPair (x y : Node) : Word :=
  (BitVec.ofNat 64 (nodeHiBit x) <<< 41) ||| (BitVec.ofNat 64 (nodeHiBit y) <<< 42)

structure PairAt (r : S54F.Row) (tree c : Nat) (v : S54F.Table) (i : Nat) (s : MachineState) : Prop where
  treeWord : s.getMem (BitVec.ofNat 64 (pairA i + 16)) = BitVec.ofNat 64 tree
  fst : r.left i < c → lowAt s (pairA i + 40) (r.pair v i).1
  snd : r.pad i ∨ r.left i + 1 < c → lowAt s (pairA i + 56) (r.pair v i).2
  bits : r.left i < c → s.getMem (BitVec.ofNat 64 (pairA i)) =
    upperPair (r.pair v i).1 (if r.left i + 1 < c then (r.pair v i).2 else 0)

structure ChainAt (s0 : MachineState) (l : Fin 4) (tree lf : Nat) (ds : List Nat)
    (c : Nat) (v : S54F.Table) (s : MachineState) : Prop where
  pc : s.pc = foldPC (chainIndex l c)
  fr : Fr s0 s
  lr : LR s0 l tree lf s
  dig : WDigs s ds (htL l)
  x1 : s.getReg .x1 = BitVec.ofNat 64 (row91 l).plain
  x5 : s.getReg .x5 = 0#64
  x11 : s.getReg .x11 = 64#64
  x12 : s.getReg .x12 = ADDR_HOUT
  x14 : s.getReg .x14 = BitVec.ofNat 64 c
  x15 : s.getReg .x15 = baseHdr l lf |||
    (BitVec.ofNat 64 (hiMaskOf (((row91 l).roots v).take (c - ((row91 l).plain+6)))) <<< 40)
  x20 : s.getReg .x20 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*c)
  x21 : s.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l + c))
  x22 : s.getReg .x22 = BitVec.ofNat 64 (pairA (pairPtr (row91 l) c))
  x23 : s.getReg .x23 = BitVec.ofNat 64 (tabBase l + (c - (row91 l).plain) * (htW l * 4))
  x24 : s.getReg .x24 = baseHdr l lf
  x25 : s.getReg .x25 = 1#64 <<< 33
  x26 : s.getReg .x26 = 0x1000#64
  x27 : s.getReg .x27 = 135#64
  x31 : s.getReg .x31 = BitVec.ofNat 64 (halfBit (row91 l) c)
  treeWord : s.getMem 0x1008#64 = BitVec.ofNat 64 tree
  zeros : c < (row91 l).plain → ∀ i < 4, s.getMem (BitVec.ofNat 64 (0x1020 + 8*i)) = 0#64
  pairs : ∀ i < (row91 l).m + 3, PairAt (row91 l) tree c v i s
  words : ∀ i < c - ((row91 l).plain+6), lowAt s (0x1010 + 16*i) (((row91 l).roots v).getD i 0)

theorem ChainAt.roots {l : Fin 4} {tree lf : Nat} {ds : List Nat} {v : S54F.Table} {s : MachineState}
    (h : ChainAt s0 l tree lf ds (row91 l).size v s) : RootsAt l lf ((row91 l).roots v) s := by
  have n : (row91 l).size - ((row91 l).plain+6) = 3 := by unfold S54F.Row.size; omega
  refine ⟨by rw [h.pc,chain_end],h.x26,?_,?_⟩
  · rw [h.x15,n,List.take_of_length_le (by exact le_refl 3)]
  · intro i hi
    have := h.words i (by omega)
    rw [lowAt,show 0x1010 + 16*i + 8 = 0x1018 + 16*i by omega] at this
    exact this

def sent (p : ParsedSig) (l : Fin 4) (c : Nat) := p.chainLike (1 + htChainOff l + c)

def walkBudget (ds : List Nat) (c : Nat) := 45 + 25 * ds.getD c 0

def ChainSpec : Prop :=
  ∀ {s0 : MachineState} {gd : PairedVerify.Item} {p : ParsedSig} {authTop : Nat}, Env s0 gd p authTop →
  ∀ (l : Fin 4) {s : MachineState} {tree lf : Nat} {ds : List Nat} {v : S54F.Table} {c : Nat},
    lf < 1024 → PairedVerify.WotsOK l ds → c < (row91 l).size → ChainAt s0 l tree lf ds c v s →
    SimRun verifyImage s ((row91 l).walkM (address tree lf) v c (ds.getD c 0)
      ((row91 l).start (fun i => ds.getD i 0) c) (sent p l c)) (walkBudget ds c)
      (fun t w k => ChainAt s0 l tree lf ds (c+1) (Function.update v c w) t ∧
        RegsPreserved lfClob s t ∧ MemEqOutside chRng s t ∧ Cost k (walkBudget ds c) (ds.getD c 0))

def prefixSteps (ds : List Nat) (c : Nat) := ∑ i ∈ Finset.range c, ds.getD i 0
def prefixBudget (ds : List Nat) (c : Nat) := 45*c + 25*prefixSteps ds c

theorem chain_prefix (X : ChainSpec) (V : Env s0 gd p authTop) (l : Fin 4)
    {s : MachineState} {tree lf : Nat} {ds : List Nat}
    (hlo : lf < 1024) (ok : PairedVerify.WotsOK l ds)
    (start : ChainAt s0 l tree lf ds 0 (fun _ _ => 0) s) (c : Nat) (hc : c ≤ (row91 l).size) :
    SimRun verifyImage s ((row91 l).runM (address tree lf) (fun i => ds.getD i 0) (sent p l) c)
      (prefixBudget ds c) (fun t v k => ChainAt s0 l tree lf ds c v t ∧ RegsPreserved lfClob s t ∧
        MemEqOutside chRng s t ∧ Cost k (prefixBudget ds c) (prefixSteps ds c)) := by
  induction c with
  | zero =>
    rw [S54F.Row.runM,show prefixBudget ds 0 = 0 by simp [prefixBudget,prefixSteps]]
    exact simPure _ (Steps.refl _) ⟨start,RegsPreserved.refl _ _,fun _ _ => rfl,
      costMono (costSteps _ _) le_rfl (Nat.zero_le _)⟩
  | succ c ih =>
    have n : prefixSteps ds (c+1) = prefixSteps ds c + ds.getD c 0 := Finset.sum_range_succ _ _
    have b : prefixBudget ds (c+1) = prefixBudget ds c + walkBudget ds c := by
      unfold prefixBudget walkBudget; rw [n]; omega
    rw [S54F.Row.runM,b,n]
    refine ((ih (by omega)).bind
      (fun t v _ ht _ => simMapBind (X V l hlo ok hc ht.1) (fun w => Function.update v c w))).conseq le_rfl ?_
    rintro u _ k ⟨t,v,k1,k2,⟨_,r1,m1,e1⟩,_,⟨w,⟨a,r2,m2,e2⟩,rfl⟩,_,rfl⟩ _
    exact ⟨a,r1.trans r2 (fun _ h => h) (fun _ h => h),m1.trans m2,costAdd e1 e2⟩

theorem covered_of_chain (X : ChainSpec) : CoveredSpec := by
  intro s0 gd p authTop V l s tree lf ds hlo ok _ fr lr dig h x1 x20 x21 x23
  have hplain : 0 < (row91 l).plain := by fin_cases l <;> decide
  have init : ChainAt s0 l tree lf ds 0 (fun _ _ => 0) s := by
    refine ⟨h.pc.trans (chain_start l).symm,fr,lr,dig,x1,h.x5,h.x11,h.x12,h.x14,?_,?_,?_,?_,?_,
      h.x24,h.x25,h.x26,h.x27,?_,h.treeWord,fun _ => h.zeros,?_,by simp⟩
    · simp only [Nat.zero_sub, List.take_zero, hiMaskOf, List.zipIdx_nil, List.foldl_nil,
        show (0#64 <<< 40) = 0#64 by decide, BitVec.or_zero]
      exact h.x15
    · rw [Nat.mul_zero, BitVec.add_zero]; exact x20
    · rw [Nat.add_zero]; exact x21
    · rw [pairPtr, if_pos hplain, Nat.zero_div]; exact h.x22
    · rw [Nat.zero_sub, Nat.zero_mul, Nat.add_zero]; exact x23
    · rw [halfBit, if_pos hplain, Nat.zero_mod]; exact h.x31
    · intro i hi
      refine ⟨h.pairTree i hi,by omega,?_,by omega⟩
      intro hp
      have pad : (row91 l).pad i := hp.resolve_right (by omega)
      rw [S54F.Row.pair, if_pos pad]
      obtain ⟨a,b⟩ := h.pad i pad
      rw [lowAt,show pairA i + 56 + 8 = pairA i + 64 by omega, a,b]
      exact ⟨rfl,show 0#64 = nodeLo1 0 by decide⟩
  have cost : prefixSteps ds (row91 l).size = PairedVerify.verifySteps l :=
    ((paired_word l ds).mp ok).2.2.trans (by fin_cases l <;> rfl)
  have budget : prefixBudget ds (row91 l).size + 33 ≤ covCyc l.val := by
    have hsz : (row91 l).size = htL l.val := by fin_cases l <;> rfl
    rw [prefixBudget, cost, hsz]
    fin_cases l <;> decide
  unfold PairedVerify.foldLeafM
  rw [row_fin, S54F.Row.foldM]
  have sim := chain_prefix X V l hlo ok init (row91 l).size le_rfl
  refine ((sim.bind (fun t v _ ht _ => roots_hash V l hlo ht.1.fr ht.1.lr v ht.1.roots)).map some).conseq
    (by omega) ?_
  rintro t _ k ⟨nd,⟨u,v,k1,k2,⟨_,r1,m1,e1⟩,_,⟨pt,hn,nt,r2,m2,e2⟩,_,rfl⟩,rfl⟩ _
  exact ⟨r1.trans r2 (fun _ h => h) (fun _ h => h),m1.trans m2,
    costMono (costAdd e1 e2) budget (by rw [cost]),nd,rfl,pt,hn,nt⟩

/-! ### Repeated HASH step in the shared walk loop -/

def foldPiece (i n : Nat) := (foldWords.drop i).take n

shrincs_block hiStep := symRun {} (foldPiece 77 3) (foldPC 77) 3
shrincs_block ptrStep := symRun {} (foldPiece 81 3) (foldPC 81) 3
shrincs_block storeStep := symRun {} (foldPiece 84 3) (foldPC 84) 3
shrincs_block backStep := symRun {} (foldPiece 88 12) (foldPC 88) 12

theorem lhu_walk_word : foldWords[80]? = some 0x0008d503#32 := rfl
theorem ecall_walk_word : foldWords[87]? = some 0x00000073#32 := rfl

theorem piece_run {i n : Nat} {r : Result}
    (sym : symRun {} (foldPiece i n) (foldPC i) n = some r)
    (bound : i+n ≤ 144) (s : MachineState) (pc : s.pc = foldPC i) (ob : r.obligs s) :
    Steps verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound sym (CodeAt.sub codeAt_fold i n (by rw [foldWords_length]; exact bound)) s pc ob

theorem nextPC (j : Nat) : foldPC j + 4#64 = foldPC (j+1) := by
  rw [foldPC,foldPC,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,BitVec.add_assoc]

abbrev walkRegs : List Reg := [.x6,.x7,.x10,.x13,.x16,.x17,.x28,.x29,.x30]

def loopPC (n : Nat) :=
  if n = 0 then foldPC 100 else foldPC 77

def pointer (l : Fin 4) (c n : Nat) : Word :=
  BitVec.ofNat 64 (tabBase l + tabOffset l (c - (row91 l).plain) n)

structure WalkAt (l : Fin 4) (lf c st n : Nat) (x : Node) (s : MachineState) : Prop where
  pc : s.pc = loopPC n
  regs : NodeRegs s .x28 .x29 .x30 x
  x5 : s.getReg .x5 = 0#64
  x11 : s.getReg .x11 = 64#64
  x12 : s.getReg .x12 = ADDR_HOUT
  x13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0
  x16 : s.getReg .x16 = BitVec.ofNat 64 n
  x25 : s.getReg .x25 = 1#64 <<< 33
  x27 : s.getReg .x27 = 135#64
  src : if c < (row91 l).plain then s.getReg .x10 = 0x1000#64 ∧ s.getReg .x17 = 0#64
        else s.getReg .x17 = pointer l c n

theorem walk_post (l : Fin 4) {c st n lf : Nat} (_hc : c < (row91 l).size)
    (hst : st+n+1 ≤ (row91 l).top c) {s : MachineState} {ans : BitVec 256}
    (pc : s.pc = foldPC 88)
    (x12 : s.getReg .x12 = ADDR_HOUT)
    (x13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0)
    (x16 : s.getReg .x16 = BitVec.ofNat 64 (n+1))
    (x25 : s.getReg .x25 = 1#64 <<< 33)
    (x27 : s.getReg .x27 = 135#64) (out : HoutAt s ans) :
    ∃ t, Steps verifyImage s 12 15 t ∧ t.pc = loopPC n ∧
      NodeRegs t .x28 .x29 .x30 (chainNodeOf ans) ∧
      t.getReg .x13 = packHdr0 0 KIND_F_HT l lf c (st+1) 0 ∧
      t.getReg .x16 = BitVec.ofNat 64 n ∧
      RegsPreserved [.x6,.x13,.x16,.x28,.x29,.x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have b := (row91 l).shape.2.2.1
  unfold S54F.Row.top S54F.Row.width at hst
  have run := piece_run backStep (by decide) s pc (by
    simp only [Result.obligs,backStep.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,x12,ADDR_HOUT]
    decide)
  let t := backStep.res.toState s
  have t16 : t.getReg .x16 = BitVec.ofNat 64 n := by
    simp only [t,Result.toState_getReg,backStep.res,RegFile.get,E.eval,BinOp.eval,x16]
    exact bv_add_neg_one (by omega)
  refine ⟨_,run,?_,?_,?_,t16,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · have h16 : (s.getReg .x16 + 18446744073709551615#64) = BitVec.ofNat 64 n := t16
    simp only [Result.toState, SymState.toState_pc, backStep.res, RegFile.get,
      E.eval, BinOp.eval, CmpOp.eval, h16, bne_iff_ne, loopPC]
    by_cases hn : n = 0
    · simp [hn]; rfl
    · rw [if_pos (ofNat_ne (b := 0) (by omega) (by decide) hn),if_neg hn]; rfl
  · have a : s.getMem ADDR_HOUT = ans.extractLsb' 0 64 := out 0 (by decide)
    have b : s.getMem (ADDR_HOUT+8#64) = ans.extractLsb' 64 64 := out 1 (by decide)
    have d : s.getMem (ADDR_HOUT+16#64) = ans.extractLsb' 128 64 := out 2 (by decide)
    obtain ⟨e0,e1,e2⟩ := chainNodeOf_parts ans
    refine ⟨?_,?_,?_⟩ <;> simp only [Result.toState_getReg,backStep.res,RegFile.get,E.eval,BinOp.eval,x12,x27,a,b,d]
    exacts [e0.symm,e1.symm,e2.symm]
  · simp only [Result.toState_getReg,backStep.res,RegFile.get,E.eval,BinOp.eval,x13,x25]
    exact packHdr0_add_step _ _ _ _ _ (by omega)

/-- The stores before ECALL leave the tree word and both absorbed endpoints alone. -/
theorem walk_store (_l : Fin 4) {c : Nat} (_hc : c < (row91 _l).size)
    {s : MachineState} {a : Nat} {x : Node} {header : Word}
    (pc : s.pc = foldPC 84) (ha : a+64 ≤ 0x1000000) (h8 : a%8 = 0)
    (x10 : s.getReg .x10 = BitVec.ofNat 64 a) (x6 : s.getReg .x6 = header)
    (node : NodeRegs s .x28 .x29 .x30 x) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = foldPC 87 ∧
      (∀ r, t.getReg r = s.getReg r) ∧
      (∀ p, p ≠ BitVec.ofNat 64 a → p ≠ BitVec.ofNat 64 (a+16) → p ≠ BitVec.ofNat 64 (a+24) →
        t.getMem p = s.getMem p) ∧ t.getMem (BitVec.ofNat 64 a) = header ∧
      t.getMem (BitVec.ofNat 64 (a+16)) = nodeLo0 x ∧ t.getMem (BitVec.ofNat 64 (a+24)) = nodeLo1 x := by
  have a16 : BitVec.ofNat 64 a + 16#64 = BitVec.ofNat 64 (a+16) := bv_ofNat_add _ _
  have a24 : BitVec.ofNat 64 a + 24#64 = BitVec.ofNat 64 (a+24) := bv_ofNat_add _ _
  have st := piece_run storeStep (by decide) s pc (by
    simp only [Result.obligs,storeStep.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a16,a24,BitVec.add_zero,x10]
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  refine ⟨_,st,rfl,fun r => by cases r <;> rfl,?_,?_,?_,?_⟩
  · intro p h0 h16 h24
    simp only [Result.toState, SymState.toState_getMem, storeStep.res, memEval, Addr.eval,
      E.eval, a16,a24,BitVec.add_zero,x10,if_neg h0,if_neg h16,if_neg h24]
  all_goals
    simp only [Result.toState, SymState.toState_getMem, storeStep.res, memEval, Addr.eval,
      E.eval, a16,a24,BitVec.add_zero,x10,x6,node.1,node.2.1,if_true]
    repeat' rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]

end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer

/-! The installed hypertree routine and its verifier interface. -/

namespace ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

theorem HtVer.blocks_eq : HtVer.blks 3 0 = 1733 := by decide


/-- The verifier descriptor contains the per-row shortened prefix length. -/
def CutDescriptor : Prop :=
  ∀ s : MachineState, RodataAt s → ∀ l : Fin 4,
    s.getMem (BitVec.ofNat 64 (0xfffa70 + 128*l.val + 8*7)) =
      BitVec.ofNat 64 (PairedVerify.row l).cuts

/-- The caller allows a larger stack and scratch region than the hypertree needs. -/
theorem htVerify_iface_of (C : CutDescriptor) (X : HtVer.CoveredSpec) (PK : HtVer.PackedSpec) : VerifyTopP.HtSpec := by
  intro s gd p pk authTop msg hpc hp htop hro pool hsig hgd hsl hat hsp hhi hL hR
  have v : HtVer.Env s gd p authTop :=
    ⟨hp, hro, pool, C s hro, hsig, hgd, hsl, ⟨pk,hat⟩, htop, hsp.1, le_trans (by decide) hsp.2.1, hhi⟩
  have key : HtVer.keyResidue s = pkUnpackSum pk := by
    have hk : pkUnpackSum pk < 5 := Nat.mod_lt _ (by decide)
    rw [HtVer.keyResidue, hat.residue, bv_ofNat_toNat_of_lt (by omega)]
  rw [← key]
  refine (HtVer.run_spec X PK v hpc hL hR).conseq le_rfl ?_
  rintro t r c ⟨hr, hc, post⟩ _
  refine ⟨⟨hr.1, hr.2.1, hr.2.2.mono ?_⟩, hc.1, ?_⟩
  · intro a ha
    simp only [HtVer.rng, stk, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at ha ⊢
    omega
  · cases r <;> exact post

end ShrincsGolfCandidate.S2769.Machine.Survive

namespace ShrincsGolfCandidate.S2769.Machine.Survive

theorem htVerify_of_chain (C : CutDescriptor) (X : HtVer.ChainSpec) : VerifyTopP.HtSpec :=
  htVerify_iface_of C (HtVer.covered_of_chain X) HtVer.packed_spec

end ShrincsGolfCandidate.S2769.Machine.Survive
