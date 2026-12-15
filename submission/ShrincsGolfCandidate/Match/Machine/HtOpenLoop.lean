import ShrincsGolfCandidate.Match.Machine.HtSignStep
import ShrincsGolfCandidate.Match.Machine.FtsOwner1

section E1HtOpenRead
namespace ShrincsGolfCandidate.S2769.Machine.Open3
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
variable {s u v : MachineState} {lf i d : Nat} {t3 : Scheme.Top}

abbrev W (n : Nat) := BitVec.ofNat 64 n
abbrev pc (n : Nat) := SG_PC_sg_pad + W (4*n)
abbrev cut (i n : Nat) := (CODE_sg_pad.drop i).take n

theorem block {i n : Nat} {r : Result} (b : symRun {} (cut i n) (pc i) 60 = some r)
    (len : i + n ≤ CODE_sg_pad.length) (hp : s.pc = pc i) (h : r.obligs s) :
    Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound b (CodeAt.sub codeAt_SG_sg_pad i n len) s hp h

shrincs_block digit := symRun {} (cut 26 6) (pc 26) 60
shrincs_block load := symRun {} (cut 32 11) (pc 32) 60
abbrev hdr (lf : Nat) : Word := 0x3000#64 ||| (W lf <<< 16)
abbrev base (lf i : Nat) := SparseAt.addr lf i 0
abbrev dest (i : Nat) := slotA (1 + htChainOff 3 + i)
abbrev val (t3 : Scheme.Top) (lf i k : Nat) := Sparse.read (t3.cache.getD lf []) i k

theorem digits : ∀ d < 43, 42#64 - W d = W (42-d) ∧
    (W d &&& 7#64) = W (d%8) ∧ (W d &&& 18446744073709551608#64) = W (8*(d/8)) := by decide +kernel

theorem getDigit (hi : i < 22) (hd : d < 43) (hp : s.pc = pc 26) (h9 : s.getReg .x9 = W i)
    (w : s.getMem (ADDR_WOTS_DIGS + W (8*i)) = W d) :
    ∃ u, Steps signImage s 6 6 u ∧ u.pc = pc 32 ∧ u.getReg .x5 = W (42-d) ∧ Fr callerClob [] s u := by
  refine ⟨_, block digit (by decide) hp ?_, rfl, ?_, frR rfl rfl _⟩
  · ev [digit.res,h9,W,shl_nat,bv_ofNat_add]
    exact av8 (by omega) (by omega)
  · ev [digit.res,h9,W,shl_nat,bv_ofNat_add]
    have eq : i * 8 + 4704 = 4704 + 8*i := by omega
    rw [eq, BitVec.ofNat_add]
    change 42#64 - s.getMem (ADDR_WOTS_DIGS + W (8*i)) = _
    rw [w]
    exact (digits _ hd).1

theorem loadArgs (hl : lf < htN 3) (hi : i < 22) (hd : d < 43) (hp : s.pc = pc 32)
    (h5 : s.getReg .x5 = W d) (h8 : s.getReg .x8 = W (base lf i)) (h9 : s.getReg .x9 = W i)
    (h18 : s.getReg .x18 = hdr lf) (cache : SparseCacheAt s t3) :
    ∃ u, Steps signImage s 11 11 u ∧ u.pc = pc 43 ∧
      ChainArgs u 3 0 lf i (8*(d/8)) (d%8) (val t3 lf i (d/8)) ∧ Fr callerClob [] s u := by
  change lf < 412 at hl
  have node := nd_iff.mp (cache.nodes lf hl i hi (d/8) (by omega))
  obtain ⟨_, rem, floor⟩ := digits d hd
  refine ⟨_, block load (by decide) hp ?_, rfl, ⟨⟨?_,?_,?_⟩,?_,rfl,?_,?_,rfl⟩, frR rfl rfl _⟩
  all_goals ev [load.res,h5,h8,h9,h18,rem,floor,W,shl_nat,bv_ofNat_add,base,SparseAt.addr]
  · refine ⟨?_,?_,?_⟩ <;> exact av8 (by omega) (by omega)
  · exact node.w0 (by unfold SparseAt.addr; omega)
  · exact node.w1 (by unfold SparseAt.addr; omega)
  · exact node.w2 (by unfold SparseAt.addr; omega)
  · rw [BitVec.or_comm]
    change hdr lf ||| BitVec.ofNat 64 (i * 2^28) = _
    rw [← shl_nat i 28]
    exact packHdr0_fHt 3 lf i (by decide) (by omega) (by omega)

end ShrincsGolfCandidate.S2769.Machine.Open3

end E1HtOpenRead

section E1HtOpenEnds
namespace ShrincsGolfCandidate.S2769.Machine.Open3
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
variable {s u v : MachineState} {lf i d : Nat} {t3 : Scheme.Top}

shrincs_block checkB := symRun {} (cut 14 2) (pc 14) 60
shrincs_block copyB := symRun {} (cut 16 10) (pc 16) 60
shrincs_block saveB := symRun {} (cut 44 8) (pc 44) 60

theorem checkRun (hi : i < 22) (hp : s.pc = pc 14) (h9 : s.getReg .x9 = W i) :
    ∃ u, Steps signImage s 2 2 u ∧ u.pc = (if i < 19 then pc 16 else pc 26) ∧ Fr callerClob [] s u := by
  refine ⟨_,block checkB (by decide) hp trivial,?_,frR rfl rfl _⟩
  ev [checkB.res,h9,W,ult_nat (show i < 2^64 by omega) (show 19 < 2^64 by decide)]
  interval_cases i <;> decide

abbrev endR (i : Nat) := (0x1610+16*i,0x1620+16*i)
def Half (s : MachineState) (j : Nat) (x : Node) :=
  s.getMem (W (0x1610+16*j)) = nodeLo0 x ∧ s.getMem (W (0x1618+16*j)) = nodeLo1 x

theorem copyRun {x : Node} (hi : i < 19) (hl : lf < htN 3) (hp : s.pc = pc 16)
    (h8 : s.getReg .x8 = W (base lf i)) (h9 : s.getReg .x9 = W i)
    (h : Nd s (SparseAt.addr lf i 6) x) :
    ∃ u, Steps signImage s 10 10 u ∧ u.pc = pc 26 ∧
      Fr (.x24 :: callerClob) [endR i] s u ∧ Half u i x ∧
      u.getReg .x24 = s.getReg .x24 ||| (W (nodeHiBit x) <<< i) := by
  change lf < 412 at hl
  have a : s.getMem (W (base lf i + 192)) = nodeLo0 x := h.w0 rfl
  have b : s.getMem (W (base lf i + 200)) = nodeLo1 x := h.w1 (by unfold base SparseAt.addr; omega)
  have c : s.getMem (W (base lf i + 208)) = W (nodeHiBit x) := h.w2 (by unfold base SparseAt.addr; omega)
  have e0 : i*16+5648 = 0x1610+16*i := by omega
  have e1 : i*16+5656 = 0x1618+16*i := by omega
  have ne : W (0x1610+16*i) ≠ W (0x1618+16*i) := by rw [ne_eq,W,W,ofNat_inj (by omega) (by omega)]; omega
  have sh : (W i).toNat % 64 = i := by rw [BitVec.toNat_ofNat]; omega
  refine ⟨_,block copyB (by decide) hp ?_,rfl,⟨SymState.regsPreserved rfl _ _,?_⟩,⟨?_,?_⟩,?_⟩
  · ev [copyB.res,h8,h9,W,shl_nat,bv_ofNat_add,base,SparseAt.addr]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> exact av8 (by omega) (by omega)
  · apply SymState.memEqOutside s _
    intro kv hkv y hy
    simp only [copyB.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
    have := hy _ List.mem_cons_self
    rcases hkv with rfl | rfl <;> ev [h9,W,shl_nat,bv_ofNat_add] <;> rintro rfl <;>
      simp only [BitVec.toNat_ofNat,endR] at this <;> omega
  · simp only [Result.toState_getMem,copyB.res,memEval,Addr.eval,E.eval,BinOp.eval,h8,h9,
      show (4#64 : Word).toNat % 64 = 4 from rfl,shl_nat,bv_ofNat_add,Nat.reducePow,e0,e1,ne,if_true,if_false,a]
  · simp only [Result.toState_getMem,copyB.res,memEval,Addr.eval,E.eval,BinOp.eval,h8,h9,
      show (4#64 : Word).toNat % 64 = 4 from rfl,shl_nat,bv_ofNat_add,Nat.reducePow,e0,e1,if_true,b]
  · simp only [Result.toState_getReg,copyB.res,RegFile.get,E.eval,BinOp.eval,h8,h9,sh,bv_ofNat_add,c]

abbrev putR (i : Nat) := (dest i,dest i+24)
abbrev nextPc (i : Nat) := if i < 22 then pc 14 else pc 52

theorem destEq (i : Nat) : dest i = 0x2de0 + 32*i := by
  change 0x2000 + 32*(111+i) = _
  omega

theorem saveRun {x : Node} (hi : i < 22) (hp : s.pc = pc 44)
    (h8 : s.getReg .x8 = W (base lf i)) (h9 : s.getReg .x9 = W i)
    (h19 : s.getReg .x19 = W (dest i)) (h : NodeRegs s .x10 .x11 .x12 x) :
    ∃ u, Steps signImage s 8 8 u ∧ u.pc = nextPc (i+1) ∧
      u.getReg .x8 = W (base lf (i+1)) ∧ u.getReg .x9 = W (i+1) ∧ u.getReg .x19 = W (dest (i+1)) ∧
      Nd u (dest i) x ∧ Fr (.x8 :: .x9 :: .x19 :: callerClob) [putR i] s u := by
  have hm := store3 (s := s) (t := saveB.res.toState s) (a := dest i) (nd := x) (fun _ => rfl)
    (by rw [destEq]; omega) (by ev [h19,W,bv_ofNat_add,Nat.add_zero]) (by ev [h19,W,bv_ofNat_add])
    (by ev [h19,W,bv_ofNat_add]) h.1 h.2.1 h.2.2
  refine ⟨_,block saveB (by decide) hp ?_,?_,?_,?_,?_,hm.1,SymState.regsPreserved rfl _ _,hm.2⟩
  · ev [saveB.res,h19,W,bv_ofNat_add,destEq]
    refine ⟨?_,?_,?_⟩ <;> exact av8 (by omega) (by omega)
  · ev [saveB.res,h9,W,bv_ofNat_add,ult_nat (show i+1 < 2^64 by omega) (show 22 < 2^64 by decide),decide_eq_true_eq,nextPc]
  · ev [saveB.res,h8,W,bv_ofNat_add,base,SparseAt.addr]; congr 1
  · ev [saveB.res,h9,W,bv_ofNat_add]
  · ev [saveB.res,h19,W,bv_ofNat_add,destEq]; congr 1

end ShrincsGolfCandidate.S2769.Machine.Open3

end E1HtOpenEnds

section E1HtOpenPrep
namespace ShrincsGolfCandidate.S2769.Machine.Open3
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
variable {s u v : MachineState} {lf i d : Nat} {t3 : Scheme.Top}

def ends (t3 : Scheme.Top) (lf : Nat) := (List.range (foldA 3)).map fun i => val t3 lf i 6
theorem endsLen : (ends t3 lf).length = 19 := by rw [ends,List.length_map,List.length_range]; rfl

structure Prefix (s : MachineState) (es : List Node) (i : Nat) : Prop where
  low : ∀ j < i, Half s j (es.getD j 0)
  pad : Half s 19 0
  high : s.getReg .x24 = W (hiMaskOf (es.take i))

theorem Prefix.keep {es : List Node} {rs : List (Nat × Nat)} (h : Prefix s es i) (hi : i ≤ 19)
    (r : u.getReg .x24 = s.getReg .x24) (m : MemEqOutside rs s u)
    (out : ∀ z ∈ rs, z.2 ≤ 0x1610 ∨ 0x1750 ≤ z.1) : Prefix u es i := by
  have keep : ∀ j ≤ 19, ∀ x, Half s j x → Half u j x := by
    intro j hj x h
    exact ⟨(mem_nat m (by omega) fun z hz => by have := out z hz; omega).trans h.1,
      (mem_nat m (by omega) fun z hz => by have := out z hz; omega).trans h.2⟩
  exact ⟨fun j hj => keep j (by omega) _ (h.low j hj),keep 19 le_rfl _ h.pad,r.trans h.high⟩

def Prior (s : MachineState) (es : List Node) (i : Nat) :=
  if i ≤ 19 then Prefix s es i else PairBlk s 3 0 es

theorem foldPre {es : List Node} (he : es.length = 19) (h : Prior s es i) :
    TreeT.FoldPre s 3 0 i es := by
  intro hi
  change 19 ≤ i at hi
  refine ⟨he,?_⟩
  change if i = 19 then EndsIn s 3 es else PairBlk s 3 0 es
  unfold Prior at h
  split_ifs at * with h1 h2
  · have eq : i = 19 := by omega
    subst i
    refine ⟨fun j hj => ?_,by have hh := h.high; rwa [List.take_of_length_le (by omega : es.length ≤ 19)] at hh⟩
    change j < 20 at hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h' | rfl
    · exact h.low _ h'
    · rw [List.getD_eq_default _ _ (by omega)]; exact h.pad
  · omega
  · omega
  · exact h

theorem extend (hi : i < 19) (h : Prefix s (ends t3 lf) i)
    (m : MemEqOutside [endR i] s u) (x : Half u i (val t3 lf i 6))
    (r : u.getReg .x24 = s.getReg .x24 ||| (W (nodeHiBit (val t3 lf i 6)) <<< i)) :
    Prefix u (ends t3 lf) (i+1) := by
  have len := endsLen (t3 := t3) (lf := lf)
  have he : i < (ends t3 lf).length := by omega
  have e : (ends t3 lf)[i] = val t3 lf i 6 := by simp [ends]
  have keep : ∀ j ≤ 19, j ≠ i → ∀ y, Half s j y → Half u j y := by
    intro j hj hn y h
    exact ⟨(mem_nat m (by omega) (by simp [endR]; omega)).trans h.1,
      (mem_nat m (by omega) (by simp [endR]; omega)).trans h.2⟩
  refine ⟨fun j hj => ?_,keep 19 le_rfl (by omega) _ h.pad,?_⟩
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
    · exact keep j (by omega) (by omega) _ (h.low j lt)
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem he,e]; exact x
  · rw [r,h.high,List.take_succ_eq_append_getElem he,e]
    have ln : ((ends t3 lf).take i).length = i := by rw [List.length_take]; omega
    simpa only [ln] using hiMaskOf_or_append ((ends t3 lf).take i) (val t3 lf i 6) (by omega)

theorem prep (hi : i < 22) (hl : lf < htN 3) (cache : SparseCacheAt s t3)
    (hp : s.pc = pc 14) (h8 : s.getReg .x8 = W (base lf i)) (h9 : s.getReg .x9 = W i)
    (prior : Prior s (ends t3 lf) i) :
    ∃ u k, k ≤ 12 ∧ Steps signImage s k k u ∧ u.pc = pc 26 ∧ Fr (.x24 :: callerClob) [(0x1610,0x1750)] s u ∧
      TreeT.FoldPre u 3 0 i (ends t3 lf) ∧ (i < 19 → Prefix u (ends t3 lf) (i+1)) := by
  obtain ⟨t,a,p,f⟩ := checkRun hi hp h9
  have g : Fr (.x24 :: callerClob) [(0x1610,0x1750)] s t := f.weaken (by decide) (by simp [FtsOwn.Sub])
  by_cases lt : i < 19
  · rw [if_pos lt] at p
    have nd := (nd_iff.mp (cache.nodes lf hl i hi 6 (by decide))).frame f.2
      (by change lf < 412 at hl; unfold SparseAt.addr; omega) (by simp)
    obtain ⟨v,b,q,y,x,r⟩ := copyRun lt hl p ((f.1 _ (by decide)).trans h8) ((f.1 _ (by decide)).trans h9) nd
    rw [Prior,if_pos (by omega)] at prior
    exact ⟨v,12,le_rfl,a.trans b,q,g.trans (y.weaken (fun _ h => h) (by simp [FtsOwn.Sub,endR]; omega)),
      fun h => absurd h (show ¬19 ≤ i by omega),fun _ => extend lt (prior.keep (by omega) (f.1 _ (by decide)) f.2 (by simp)) y.2 x r⟩
  · rw [if_neg lt] at p
    exact ⟨t,2,by decide,a,p,g,(foldPre endsLen prior).keep (by decide) (f.1 _ (by decide)) f.2 (by simp),fun h => absurd h lt⟩
end ShrincsGolfCandidate.S2769.Machine.Open3

end E1HtOpenPrep

section E1HtOpenResume
namespace ShrincsGolfCandidate.S2769.Machine.Open3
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
variable {s u v : MachineState} {lf i d : Nat} {t3 : Scheme.Top}

def chain (t3 : Scheme.Top) (lf i d : Nat) :=
  TreeT.runM 3 0 lf i (ends t3 lf) (8*(d/8)) (d%8) (val t3 lf i (d/8))

theorem openEq (t3 : Scheme.Top) (lf : Nat) (ds : List Nat) :
    Sparse.openM lf (t3.cache.getD lf []) ds =
    seqM (fun i => chain t3 lf i (42-ds.getD i 0)) 22 0 := by
  unfold Sparse.openM
  apply congrArg (fun f => seqM f 22 0)
  funext i
  simp only [chain,TreeT.runM,Sparse.resumeM]
  split <;> rfl

abbrev callR := [(0x1000,0x1060),(0x3600,0x38d0)]
structure ResultAt (t3 : Scheme.Top) (lf i : Nat) (s u : MachineState) (x : Node) : Prop where
  hp : u.pc = pc 44
  nd : NodeRegs u .x10 .x11 .x12 x
  fr : Fr callerClob callR s u
  pair : 19 ≤ i → PairBlk u 3 0 (ends t3 lf)

theorem callRun (hi : i < 22) (hd : d < 43) (hp : s.pc = pc 43)
    (args : ChainArgs s 3 0 lf i (8*(d/8)) (d%8) (val t3 lf i (d/8)))
    (pre : TreeT.FoldPre s 3 0 i (ends t3 lf)) :
    Run s (chain t3 lf i d) 400 7 (ResultAt t3 lf i s) := by
  obtain ⟨r,a,b,rt,hr,ha,hb⟩ : ∃ r a b, TreeT.Rt 3 i r a b ∧ r ≤ 221 ∧ a ≤ 23 ∧ b ≤ 25 := by
    rcases lt_trichotomy i (foldA 3) with h|h|h
    · exact ⟨33,19,21,Or.inl ⟨h,rfl,rfl,rfl⟩,by decide,by decide,by decide⟩
    · exact ⟨221,23,25,Or.inr (Or.inl ⟨h,rfl,rfl,rfl⟩),by decide,by decide,by decide⟩
    · exact ⟨45,23,25,Or.inr (Or.inr ⟨h,rfl,rfl,rfl⟩),by decide,by decide,by decide⟩
  have entry := TreeT.directEntry SparseAt.calls.2.2.2.2.2 s hp 0
  have run := TreeT.chainCall (off := 0xf68#64) treeAt_SG s entry 3 0 lf i (8*(d/8)) (d%8)
    (val t3 lf i (d/8)) (ends t3 lf) rt (by decide) hi (by change _ ≤ 42; omega) pre
    args.node args.hdr args.tree args.st args.n args.z
  have h1 := Nat.mul_le_mul ha (show d%8 ≤ 7 by omega)
  have h2 := Nat.mul_le_mul hb (show d%8 ≤ 7 by omega)
  refine SimRun.conseq run (by omega) ?_
  rintro t x k ⟨p,n,g,m,q,c⟩ _
  exact ⟨⟨p,n,⟨g,m⟩,q⟩,ShrincsGolfCandidate.S2795.Machine.TreeT.cost_mono c (by omega) (by omega)⟩

theorem resumeRun (hi : i < 22) (hd : d < 43) (hl : lf < htN 3) (hp : s.pc = pc 26)
    (cache : SparseCacheAt s t3) (w : s.getMem (ADDR_WOTS_DIGS + W (8*i)) = W d)
    (h8 : s.getReg .x8 = W (base lf i)) (h9 : s.getReg .x9 = W i)
    (h18 : s.getReg .x18 = hdr lf) (pre : TreeT.FoldPre s 3 0 i (ends t3 lf)) :
    Run s (chain t3 lf i (42-d)) 417 7 (ResultAt t3 lf i s) := by
  obtain ⟨t,a,p,h5,f⟩ := getDigit hi hd hp h9 w
  have ct : SparseCacheAt t t3 := cache.frame fun a _ => f.2 a (by simp)
  obtain ⟨u,b,q,args,g⟩ := loadArgs hl hi (by omega) p h5 ((f.1 _ (by decide)).trans h8)
    ((f.1 _ (by decide)).trans h9) ((f.1 _ (by decide)).trans h18) ct
  have fg := f.trans g
  have run := callRun hi (by omega) q args (pre.keep (by decide) (fg.1 _ (by decide)) fg.2 (by simp))
  refine (Run.steps (a.trans b) le_rfl run).mono le_rfl le_rfl ?_
  rintro v x ⟨pv,nd,fv,pair⟩
  exact ⟨pv,nd,(fg.weaken (fun _ h => h) (by simp [FtsOwn.Sub])).trans fv,pair⟩

end ShrincsGolfCandidate.S2769.Machine.Open3

end E1HtOpenResume

section E1HtOpenLoop
namespace ShrincsGolfCandidate.S2769.Machine.Open3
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
variable {s u v : MachineState} {lf i d : Nat} {t3 : Scheme.Top}

abbrev loopC := Reg.x8 :: .x9 :: .x19 :: .x24 :: callerClob
abbrev loopR := [(0x1000,0x1060),(0x1600,0x1780),(0x3600,0x38d0),(0x2de0,0x30a0)]

structure Inv (s : MachineState) (t3 : Scheme.Top) (lf i : Nat) (xs : List Node) (u : MachineState) : Prop where
  hp : u.pc = nextPc i
  h8 : u.getReg .x8 = W (base lf i)
  h9 : u.getReg .x9 = W i
  h19 : u.getReg .x19 = W (dest i)
  fr : Fr loopC loopR s u
  prior : Prior u (ends t3 lf) i
  out : ∀ j < i, Nd u (dest j) (xs.getD j 0)

theorem priorNext (hi : i < 22) {w : MachineState} {es : List Node}
    (part : i < 19 → Prefix u es (i+1)) (h : Fr callerClob callR u v)
    (pair : 19 ≤ i → PairBlk v 3 0 es)
    (f : Fr (.x8 :: .x9 :: .x19 :: callerClob) [putR i] v w) : Prior w es (i+1) := by
  unfold Prior
  split
  · have g := (part (by omega)).keep (by omega) (h.1 _ (by decide)) h.2 (by decide)
    exact g.keep (by omega) (f.1 _ (by decide)) f.2 (by simp [putR,destEq]; omega)
  · exact TreeT.pairKeep (by decide) (pair (by omega)) f.2 (by
      simp [putR,destEq]; omega)

theorem step {xs : List Node} {ds : List Nat} (cache : SparseCacheAt s t3) (hl : lf < htN 3)
    (digits : WDigs s ds (htL 3)) (hd : ds.getD i 0 < 43)
    (h18 : s.getReg .x18 = hdr lf) (hi : i < 22) (hlen : xs.length = i) (h : Inv s t3 lf i xs u) :
    Run u (chain t3 lf i (42-ds.getD i 0)) 437 7 (fun w x => Inv s t3 lf (i+1) (xs ++ [x]) w) := by
  have cu : SparseCacheAt u t3 := cache.frame fun a ha => h.fr.2 a (by simp [loopR]; omega)
  obtain ⟨t,k,hk,a,p,f,pre,low⟩ := prep hi hl cu (by rw [h.hp,nextPc,if_pos hi]) h.h8 h.h9 h.prior
  have f1 := h.fr.trans (f.weaken (by decide) (by simp [FtsOwn.Sub,loopR]))
  have ct : SparseCacheAt t t3 := cache.frame fun a ha => f1.2 a (by simp [loopR]; omega)
  have dig := HtS.wdigs_frame f1.2 digits (by decide) (by decide)
  have r := resumeRun hi hd hl p ct (dig i hi) ((f.1 _ (by decide)).trans h.h8)
    ((f.1 _ (by decide)).trans h.h9) ((f1.1 _ (by decide)).trans h18) pre
  refine Run.mono (K := k+417+8) (B := 7) ?_ (by omega) le_rfl (fun _ _ h => h)
  refine Run.andThen (c := 8) (Run.steps a le_rfl r) ?_
  rintro v x ⟨pv,nd,g,pair⟩
  have f2 := f1.trans (g.weaken (by decide) (by simp [FtsOwn.Sub,callR,loopR]))
  obtain ⟨w,b,pw,w8,w9,w19,nw,y⟩ := saveRun hi pv
    ((g.1 _ (by decide)).trans ((f.1 _ (by decide)).trans h.h8))
    ((g.1 _ (by decide)).trans ((f.1 _ (by decide)).trans h.h9))
    ((g.1 _ (by decide)).trans ((f.1 _ (by decide)).trans h.h19)) nd
  have sub : FtsOwn.Sub [putR i] loopR := by
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨(0x2de0,0x30a0),by decide,by simp [putR,destEq],by simp [putR,destEq]; omega⟩
  refine ⟨w,8,le_rfl,b,pw,w8,w9,w19,f2.trans (y.weaken (by decide) sub),priorNext hi low g pair y,?_⟩
  intro j hj
  rw [getD_push,hlen]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
  · rw [if_pos lt]
    have n := h.out j lt
    have bd : dest j + 24 ≤ 2^64 := by rw [destEq]; omega
    exact ((n.frame f.2 bd (by simp [destEq]; omega)).frame g.2 bd (by simp [destEq,callR]; omega)).frame y.2 bd
      (by simp [putR,destEq]; omega)
  · rw [if_neg (lt_irrefl _),if_pos rfl]; exact nw

theorem loopRun {ds : List Nat} (cache : SparseCacheAt s t3) (hl : lf < htN 3)
    (digits : WDigs s ds (htL 3)) (hd : ∀ c, ds.getD c 0 < htW 3)
    (hp : s.pc = pc 14) (h8 : s.getReg .x8 = W (base lf 0)) (h9 : s.getReg .x9 = 0#64)
    (h18 : s.getReg .x18 = hdr lf) (h19 : s.getReg .x19 = W (dest 0))
    (h24 : s.getReg .x24 = 0#64) (pad : Half s 19 0) :
    Run s (Sparse.openM lf (t3.cache.getD lf []) ds) (22*437) (22*7)
      fun u xs => xs.length = 22 ∧ Inv s t3 lf 22 xs u := by
  rw [openEq]
  refine Run.seq (K := 437) (B := 7) (Inv s t3 lf) (fun i xs u hi len inv => step cache hl digits (hd i) h18 hi len inv)
    ⟨hp,h8,h9,h19,Fr.refl _ _ _,?_,fun j hj => by omega⟩
  rw [Prior,if_pos (by decide)]
  exact ⟨fun j hj => by omega,pad,h24⟩

/-! ### Hybrid VM (`ColdSteps` + `TRun`) lift for `Open3` -/

section Hyb

open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNatWrap

theorem block_cold {i n : Nat} {r : Result} (b : symRun {} (cut i n) (pc i) 60 = some r)
    (len : i + n ≤ CODE_sg_pad.length) (hp : s.pc = pc i) (h : r.obligsSafe s)
    (hcs : symRunConstSafe {} (cut i n) (pc i) 60 SymState.init = true := by decide)
    (hcold : coldRangeBool (pc i) (cut i n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound b (CodeAt.sub codeAt_SG_sg_pad i n len) s hp h hcs hcold

theorem getDigit_cold (hi : i < 22) (hd : d < 43) (hp : s.pc = pc 26) (h9 : s.getReg .x9 = W i)
    (w : s.getMem (ADDR_WOTS_DIGS + W (8*i)) = W d) :
    ∃ u, ColdSteps s 6 6 u ∧ u.pc = pc 32 ∧ u.getReg .x5 = W (42-d) ∧ Fr callerClob [] s u := by
  refine ⟨_, block_cold digit (by decide) hp ?_, rfl, ?_, frR rfl rfl _⟩
  · evS [digit.res,h9,W,shl_nat,bv_ofNat_add]
    exact sav8Lo (by omega) (by omega)
  · ev [digit.res,h9,W,shl_nat,bv_ofNat_add]
    have eq : i * 8 + 4704 = 4704 + 8*i := by omega
    rw [eq, BitVec.ofNat_add]
    change 42#64 - s.getMem (ADDR_WOTS_DIGS + W (8*i)) = _
    rw [w]
    exact (digits _ hd).1

theorem loadArgs_cold (hl : lf < htN 3) (hi : i < 22) (hd : d < 43) (hp : s.pc = pc 32)
    (h5 : s.getReg .x5 = W d) (h8 : s.getReg .x8 = W (base lf i)) (h9 : s.getReg .x9 = W i)
    (h18 : s.getReg .x18 = hdr lf) (cache : SparseCacheAt s t3) :
    ∃ u, ColdSteps s 11 11 u ∧ u.pc = pc 43 ∧
      ChainArgs u 3 0 lf i (8*(d/8)) (d%8) (val t3 lf i (d/8)) ∧ Fr callerClob [] s u := by
  change lf < 412 at hl
  have node := nd_iff.mp (cache.nodes lf hl i hi (d/8) (by omega))
  obtain ⟨_, rem, floor⟩ := digits d hd
  refine ⟨_, block_cold load (by decide) hp ?_, rfl, ⟨⟨?_,?_,?_⟩,?_,rfl,?_,?_,rfl⟩, frR rfl rfl _⟩
  · evS [load.res,h5,h8,h9,h18,rem,floor,W,shl_nat,bv_ofNat_add,base,SparseAt.addr]
    refine ⟨?_,?_,?_⟩ <;> exact sav8Lo (by omega) (by omega)
  all_goals ev [load.res,h5,h8,h9,h18,rem,floor,W,shl_nat,bv_ofNat_add,base,SparseAt.addr]
  · exact node.w0 (by unfold SparseAt.addr; omega)
  · exact node.w1 (by unfold SparseAt.addr; omega)
  · exact node.w2 (by unfold SparseAt.addr; omega)
  · rw [BitVec.or_comm]
    change hdr lf ||| BitVec.ofNat 64 (i * 2^28) = _
    rw [← shl_nat i 28]
    exact packHdr0_fHt 3 lf i (by decide) (by omega) (by omega)

theorem checkRun_cold (hi : i < 22) (hp : s.pc = pc 14) (h9 : s.getReg .x9 = W i) :
    ∃ u, ColdSteps s 2 2 u ∧ u.pc = (if i < 19 then pc 16 else pc 26) ∧ Fr callerClob [] s u := by
  refine ⟨_,block_cold checkB (by decide) hp trivial,?_,frR rfl rfl _⟩
  ev [checkB.res,h9,W,ult_nat (show i < 2^64 by omega) (show 19 < 2^64 by decide)]
  interval_cases i <;> decide

theorem copyRun_cold {x : Node} (hi : i < 19) (hl : lf < htN 3) (hp : s.pc = pc 16)
    (h8 : s.getReg .x8 = W (base lf i)) (h9 : s.getReg .x9 = W i)
    (h : Nd s (SparseAt.addr lf i 6) x) :
    ∃ u, ColdSteps s 10 10 u ∧ u.pc = pc 26 ∧
      Fr (.x24 :: callerClob) [endR i] s u ∧ Half u i x ∧
      u.getReg .x24 = s.getReg .x24 ||| (W (nodeHiBit x) <<< i) := by
  change lf < 412 at hl
  have a : s.getMem (W (base lf i + 192)) = nodeLo0 x := h.w0 rfl
  have b : s.getMem (W (base lf i + 200)) = nodeLo1 x := h.w1 (by unfold base SparseAt.addr; omega)
  have c : s.getMem (W (base lf i + 208)) = W (nodeHiBit x) := h.w2 (by unfold base SparseAt.addr; omega)
  have e0 : i*16+5648 = 0x1610+16*i := by omega
  have e1 : i*16+5656 = 0x1618+16*i := by omega
  have ne : W (0x1610+16*i) ≠ W (0x1618+16*i) := by rw [ne_eq,W,W,ofNat_inj (by omega) (by omega)]; omega
  have sh : (W i).toNat % 64 = i := by rw [BitVec.toNat_ofNat]; omega
  refine ⟨_,block_cold copyB (by decide) hp ?_,rfl,⟨SymState.regsPreserved rfl _ _,?_⟩,⟨?_,?_⟩,?_⟩
  · evS [copyB.res,h8,h9,W,shl_nat,bv_ofNat_add,base,SparseAt.addr]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> exact sav8Lo (by omega) (by omega)
  · apply SymState.memEqOutside s _
    intro kv hkv y hy
    simp only [copyB.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
    have := hy _ List.mem_cons_self
    rcases hkv with rfl | rfl <;> ev [h9,W,shl_nat,bv_ofNat_add] <;> rintro rfl <;>
      simp only [BitVec.toNat_ofNat,endR] at this <;> omega
  · simp only [Result.toState_getMem,copyB.res,memEval,Addr.eval,E.eval,BinOp.eval,h8,h9,
      show (4#64 : Word).toNat % 64 = 4 from rfl,shl_nat,bv_ofNat_add,Nat.reducePow,e0,e1,ne,if_true,if_false,a]
  · simp only [Result.toState_getMem,copyB.res,memEval,Addr.eval,E.eval,BinOp.eval,h8,h9,
      show (4#64 : Word).toNat % 64 = 4 from rfl,shl_nat,bv_ofNat_add,Nat.reducePow,e0,e1,if_true,b]
  · simp only [Result.toState_getReg,copyB.res,RegFile.get,E.eval,BinOp.eval,h8,h9,sh,bv_ofNat_add,c]

theorem saveRun_cold {x : Node} (hi : i < 22) (hp : s.pc = pc 44)
    (h8 : s.getReg .x8 = W (base lf i)) (h9 : s.getReg .x9 = W i)
    (h19 : s.getReg .x19 = W (dest i)) (h : NodeRegs s .x10 .x11 .x12 x) :
    ∃ u, ColdSteps s 8 8 u ∧ u.pc = nextPc (i+1) ∧
      u.getReg .x8 = W (base lf (i+1)) ∧ u.getReg .x9 = W (i+1) ∧ u.getReg .x19 = W (dest (i+1)) ∧
      Nd u (dest i) x ∧ Fr (.x8 :: .x9 :: .x19 :: callerClob) [putR i] s u := by
  have hm := store3 (s := s) (t := saveB.res.toState s) (a := dest i) (nd := x) (fun _ => rfl)
    (by rw [destEq]; omega) (by ev [h19,W,bv_ofNat_add,Nat.add_zero]) (by ev [h19,W,bv_ofNat_add])
    (by ev [h19,W,bv_ofNat_add]) h.1 h.2.1 h.2.2
  refine ⟨_,block_cold saveB (by decide) hp ?_,?_,?_,?_,?_,hm.1,SymState.regsPreserved rfl _ _,hm.2⟩
  · evS [saveB.res,h19,W,bv_ofNat_add,destEq]
    refine ⟨?_,?_,?_⟩ <;> exact sav8Lo (by omega) (by omega)
  · ev [saveB.res,h9,W,bv_ofNat_add,ult_nat (show i+1 < 2^64 by omega) (show 22 < 2^64 by decide),decide_eq_true_eq,nextPc]
  · ev [saveB.res,h8,W,bv_ofNat_add,base,SparseAt.addr]; congr 1
  · ev [saveB.res,h9,W,bv_ofNat_add]
  · ev [saveB.res,h19,W,bv_ofNat_add,destEq]; congr 1

theorem prep_cold (hi : i < 22) (hl : lf < htN 3) (cache : SparseCacheAt s t3)
    (hp : s.pc = pc 14) (h8 : s.getReg .x8 = W (base lf i)) (h9 : s.getReg .x9 = W i)
    (prior : Prior s (ends t3 lf) i) :
    ∃ u k, k ≤ 12 ∧ ColdSteps s k k u ∧ u.pc = pc 26 ∧ Fr (.x24 :: callerClob) [(0x1610,0x1750)] s u ∧
      TreeT.FoldPre u 3 0 i (ends t3 lf) ∧ (i < 19 → Prefix u (ends t3 lf) (i+1)) := by
  obtain ⟨t,a,p,f⟩ := checkRun_cold hi hp h9
  have g : Fr (.x24 :: callerClob) [(0x1610,0x1750)] s t := f.weaken (by decide) (by simp [FtsOwn.Sub])
  by_cases lt : i < 19
  · rw [if_pos lt] at p
    have nd := (nd_iff.mp (cache.nodes lf hl i hi 6 (by decide))).frame f.2
      (by change lf < 412 at hl; unfold SparseAt.addr; omega) (by simp)
    obtain ⟨v,b,q,y,x,r⟩ := copyRun_cold lt hl p ((f.1 _ (by decide)).trans h8) ((f.1 _ (by decide)).trans h9) nd
    rw [Prior,if_pos (by omega)] at prior
    exact ⟨v,12,le_rfl,a.trans b,q,g.trans (y.weaken (fun _ h => h) (by simp [FtsOwn.Sub,endR]; omega)),
      fun h => absurd h (show ¬19 ≤ i by omega),fun _ => extend lt (prior.keep (by omega) (f.1 _ (by decide)) f.2 (by simp)) y.2 x r⟩
  · rw [if_neg lt] at p
    exact ⟨t,2,by decide,a,p,g,(foldPre endsLen prior).keep (by decide) (f.1 _ (by decide)) f.2 (by simp),fun h => absurd h lt⟩

private theorem call_pc43_cold (hp : s.pc = pc 43) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = SG_PC_run_fold ∧ t.getReg .x1 &&& ~~~1#64 = pc 44 ∧
      RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨w, off, hc_at, hdec, htgt⟩ := SparseAt.calls.2.2.2.2.2
  have hp' : s.pc = SG_PC_sg_pad + 0xac#64 := hp
  have hf : fetch sgGuestImage s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at (codeAt_sgGuest_of_sign hc_at) 0 w rfl s (by rw [hp', BitVec.add_zero]), hdec]
  have st := PSteps.of_jal (P := ColdPC) hf (by rw [hp']; unfold ColdPC; decide)
  refine ⟨_, st, ?_, ?_, fun r hr => ?_, fun _ => rfl⟩
  · change s.pc + signExtend21 off = SG_PC_run_fold; rw [hp']; exact htgt
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hp']; decide
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro he; exact hr (by simp [he]))]

theorem callRun_hyb (hi : i < 22) (hd : d < 43) (hp : s.pc = pc 43)
    (args : ChainArgs s 3 0 lf i (8*(d/8)) (d%8) (val t3 lf i (d/8)))
    (pre : TreeT.FoldPre s 3 0 i (ends t3 lf)) :
    TRun s (chain t3 lf i d) 4620 7 (ResultAt t3 lf i s) := by
  obtain ⟨u, hst, hupc, hux1, hur, hum⟩ := call_pc43_cold hp
  have huArgs : ChainArgs u 3 0 lf i (8*(d/8)) (d%8) (val t3 lf i (d/8)) :=
    ⟨⟨(hur .x10 (by decide)).trans args.node.1, (hur .x11 (by decide)).trans args.node.2.1, (hur .x12 (by decide)).trans args.node.2.2⟩,
      (hur .x13 (by decide)).trans args.hdr, (hur .x14 (by decide)).trans args.tree,
      (hur .x15 (by decide)).trans args.st, (hur .x16 (by decide)).trans args.n, (hur .x17 (by decide)).trans args.z⟩
  have hmod : d % 8 ≤ 7 := by omega
  have hsum : 8 * (d / 8) + d % 8 = d := by omega
  unfold chain TreeT.runM
  by_cases hlt : i < foldA 3
  · rw [if_pos hlt]
    have hrun := TopRun.of_hybRun (hyb_run_fold_low u hupc 3 0 lf i (8*(d/8)) (d%8) (val t3 lf i (d/8)) (by decide) hlt (by omega) huArgs)
    refine (TRun.steps (c := 21) (K := 360) (B := 7) hst (by decide) (by decide) (hrun.conseq (m₂ := 360 + 18 * 7) (by omega) ?_)).mono (by omega) (by omega) fun _ _ h => h
    rintro t y c ⟨hnd, ⟨htpc, htr, htm⟩, hc1, hc2⟩ _
    have hsub : FtsOwn.Sub [(0x1000, 0x1060)] callR := by simp [FtsOwn.Sub, callR]
    refine ⟨⟨htpc.trans hux1, hnd, ?_, fun h19 => absurd h19 (by change i < 19 at hlt; omega)⟩, by omega, by omega⟩
    have hf1 : Fr callerClob [] s u := ⟨hur.mono (by decide), fun a _ => hum a⟩
    have hf2 : Fr callerClob callR u t := ⟨htr.mono (by decide), htm.mono fun a ha r hr => by
      obtain ⟨r', h1, h2, h3⟩ := hsub r hr; have := ha r' h1; omega⟩
    exact (hf1.weaken (fun _ h => h) (by simp [FtsOwn.Sub])).trans hf2
  · rw [if_neg hlt]
    have hge : foldA 3 ≤ i := by omega
    obtain ⟨hes, hpre_s⟩ := pre hge
    have hpre_u : if i = foldA 3 then EndsIn u 3 (ends t3 lf) else PairBlk u 3 0 (ends t3 lf) := by
      split_ifs at hpre_s ⊢
      · exact ⟨fun j hj => by rw [hum, hum]; exact hpre_s.mem j hj, by rw [hur .x24 (by decide)]; exact hpre_s.hi⟩
      · exact TreeT.pairKeep (rs := []) (by decide) hpre_s (fun a _ => hum a) (by simp)
    have hrun := TopRun.of_hybRun (hyb_run_fold_high u hupc 3 0 lf i (8*(d/8)) (d%8) (val t3 lf i (d/8)) (ends t3 lf)
      (by decide) hge hi (by change _ ≤ 42; omega) hes huArgs hpre_u)
    have hfc : foldCHyb 3 i ≤ 4400 := by unfold foldCHyb; split_ifs <;> decide
    refine (TRun.steps (c := 21) (K := 4596) (B := 7) hst (by decide) (by decide) (hrun.conseq (m₂ := 4596 + 18 * 7) (by omega) ?_)).mono (by omega) (by omega) fun _ _ h => h
    rintro t y c ⟨hnd, hpb, ⟨htpc, htr, htm⟩, hc1, hc2⟩ _
    refine ⟨⟨htpc.trans hux1, hnd, ?_, fun _ => hpb⟩, by omega, by omega⟩
    have hf1 : Fr callerClob [] s u := ⟨hur.mono (by decide), fun a _ => hum a⟩
    have hf2 : Fr callerClob callR u t := ⟨htr.mono (by decide), htm⟩
    exact (hf1.weaken (fun _ h => h) (by simp [FtsOwn.Sub])).trans hf2

theorem resumeRun_hyb (hi : i < 22) (hd : d < 43) (hl : lf < htN 3) (hp : s.pc = pc 26)
    (cache : SparseCacheAt s t3) (w : s.getMem (ADDR_WOTS_DIGS + W (8*i)) = W d)
    (h8 : s.getReg .x8 = W (base lf i)) (h9 : s.getReg .x9 = W i)
    (h18 : s.getReg .x18 = hdr lf) (pre : TreeT.FoldPre s 3 0 i (ends t3 lf)) :
    TRun s (chain t3 lf i (42-d)) 4977 7 (ResultAt t3 lf i s) := by
  obtain ⟨t,a,p,h5,f⟩ := getDigit_cold hi hd hp h9 w
  have ct : SparseCacheAt t t3 := cache.frame fun a _ => f.2 a (by simp)
  obtain ⟨u,b,q,args,g⟩ := loadArgs_cold hl hi (by omega) p h5 ((f.1 _ (by decide)).trans h8)
    ((f.1 _ (by decide)).trans h9) ((f.1 _ (by decide)).trans h18) ct
  have fg := f.trans g
  have run := callRun_hyb hi (by omega) q args (pre.keep (by decide) (fg.1 _ (by decide)) fg.2 (by simp))
  refine (TRun.steps (c := 357) (a.trans b) (by decide) (by decide) run).mono (by decide) le_rfl ?_
  rintro v x ⟨pv,nd,fv,pair⟩
  exact ⟨pv,nd,(fg.weaken (fun _ h => h) (by simp [FtsOwn.Sub])).trans fv,pair⟩

theorem step_hyb {xs : List Node} {ds : List Nat} (cache : SparseCacheAt s t3) (hl : lf < htN 3)
    (digits : WDigs s ds (htL 3)) (hd : ds.getD i 0 < 43)
    (h18 : s.getReg .x18 = hdr lf) (hi : i < 22) (hlen : xs.length = i) (h : Inv s t3 lf i xs u) :
    TRun u (chain t3 lf i (42-ds.getD i 0)) 5397 7 (fun w x => Inv s t3 lf (i+1) (xs ++ [x]) w) := by
  have cu : SparseCacheAt u t3 := cache.frame fun a ha => h.fr.2 a (by simp [loopR]; omega)
  obtain ⟨t,k,hk,a,p,f,pre,low⟩ := prep_cold hi hl cu (by rw [h.hp,nextPc,if_pos hi]) h.h8 h.h9 h.prior
  have f1 := h.fr.trans (f.weaken (by decide) (by simp [FtsOwn.Sub,loopR]))
  have ct : SparseCacheAt t t3 := cache.frame fun a ha => f1.2 a (by simp [loopR]; omega)
  have dig := HtS.wdigs_frame f1.2 digits (by decide) (by decide)
  have r := resumeRun_hyb hi hd hl p ct (dig i hi) ((f.1 _ (by decide)).trans h.h8)
    ((f.1 _ (by decide)).trans h.h9) ((f1.1 _ (by decide)).trans h18) pre
  refine TRun.mono (K := 252 + 4977 + 168) (B := 7) ?_ (by omega) le_rfl (fun _ _ h => h)
  refine TRun.andThen (c := 168) (TRun.steps (c := 252) a (by omega) (by omega) r) ?_
  rintro v x ⟨pv,nd,g,pair⟩
  have f2 := f1.trans (g.weaken (by decide) (by simp [FtsOwn.Sub,callR,loopR]))
  obtain ⟨w,b,pw,w8,w9,w19,nw,y⟩ := saveRun_cold hi pv
    ((g.1 _ (by decide)).trans ((f.1 _ (by decide)).trans h.h8))
    ((g.1 _ (by decide)).trans ((f.1 _ (by decide)).trans h.h9))
    ((g.1 _ (by decide)).trans ((f.1 _ (by decide)).trans h.h19)) nd
  have sub : FtsOwn.Sub [putR i] loopR := by
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨(0x2de0,0x30a0),by decide,by simp [putR,destEq],by simp [putR,destEq]; omega⟩
  refine ⟨w,8,8,by decide,by decide,b,pw,w8,w9,w19,f2.trans (y.weaken (by decide) sub),priorNext hi low g pair y,?_⟩
  intro j hj
  rw [getD_push,hlen]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
  · rw [if_pos lt]
    have n := h.out j lt
    have bd : dest j + 24 ≤ 2^64 := by rw [destEq]; omega
    exact ((n.frame f.2 bd (by simp [destEq]; omega)).frame g.2 bd (by simp [destEq,callR]; omega)).frame y.2 bd
      (by simp [putR,destEq]; omega)
  · rw [if_neg (lt_irrefl _),if_pos rfl]; exact nw

theorem loopRun_hyb {ds : List Nat} (cache : SparseCacheAt s t3) (hl : lf < htN 3)
    (digits : WDigs s ds (htL 3)) (hd : ∀ c, ds.getD c 0 < htW 3)
    (hp : s.pc = pc 14) (h8 : s.getReg .x8 = W (base lf 0)) (h9 : s.getReg .x9 = 0#64)
    (h18 : s.getReg .x18 = hdr lf) (h19 : s.getReg .x19 = W (dest 0))
    (h24 : s.getReg .x24 = 0#64) (pad : Half s 19 0) :
    TRun s (Sparse.openM lf (t3.cache.getD lf []) ds) (22*5397) (22*7)
      fun u xs => xs.length = 22 ∧ Inv s t3 lf 22 xs u := by
  rw [openEq]
  refine TRun.seq (K := 5397) (B := 7) (Inv s t3 lf) (fun i xs u hi len inv => step_hyb cache hl digits (hd i) h18 hi len inv)
    ⟨hp,h8,h9,h19,Fr.refl _ _ _,?_,fun j hj => by omega⟩
  rw [Prior,if_pos (by decide)]
  exact ⟨fun j hj => by omega,pad,h24⟩

end Hyb

end ShrincsGolfCandidate.S2769.Machine.Open3

end E1HtOpenLoop

/-! A shared newest-first lookup for the three saved selections and the
two lower failure lists. Return the one-based index and record pointer,
or two zero words when absent. -/
namespace ShrincsGolfCandidate.S2769.Machine.Retry.Probe
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open FtsOwn
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

abbrev W := BitVec.ofNat 64
abbrev pc (i : Nat) := W (0x4dc4+4*i)
abbrev part (i n : Nat) := (CODE_SG_scan.drop i).take n
shrincs_block check := symRun {} (part 0 1) (pc 0) 60
shrincs_block read := symRun {} (part 1 5) (pc 1) 60
shrincs_block found := symRun {} (part 6 2) (pc 6) 60
shrincs_block miss := symRun {} (part 8 2) (pc 8) 60
abbrev changes := [Reg.x10,.x14,.x15]
abbrev addr (b d i : Nat) := b+i*d
variable {s t : MachineState} {b d n : Nat} {key : Word}

structure Input (s : MachineState) (b d n : Nat) (key : Word) : Prop where
  start : s.pc = pc 0
  count : s.getReg .x10 = W n
  base : s.getReg .x11 = W b
  stride : s.getReg .x12 = W d
  keyReg : s.getReg .x13 = key

def Output (t : MachineState) (b d : Nat) : Option Nat → Prop
  | none => t.getReg .x10 = 0#64 ∧ t.getReg .x14 = 0#64
  | some i => t.getReg .x10 = W (i+1) ∧ t.getReg .x14 = W (addr b d i)

section

theorem first (h : Input s b d n key) (hn : n ≤ REJ_CAP+1) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = (if n = 0 then pc 8 else pc 1) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ y, t.getMem y = s.getMem y := by
  refine ⟨_,symRun_sound check (CodeAt.sub codeAt_SG_scan 0 1 (by decide)) s h.start trivial,?_,fun r => by cases r <;> rfl,fun _ => rfl⟩
  ev [check.res,h.count,W,beq_iff_eq]
  unfold REJ_CAP at hn
  by_cases e : n = 0
  · subst n; rfl
  · rw [if_neg e, if_neg (by exact fun hh => e ((ofNat_inj (a := n) (b := 0) (by omega) (by decide)).mp hh))]

theorem probe (hp : s.pc = pc 1) (x10 : s.getReg .x10 = W (n+1)) (x11 : s.getReg .x11 = W b)
    (x12 : s.getReg .x12 = W d) (x13 : s.getReg .x13 = key)
    (valid : addr b d n % 8 = 0 ∧ addr b d n + 8 ≤ 2^24) :
    ∃ t, Steps signImage s 5 8 t ∧ t.pc = (if cell s (addr b d n) = key then pc 6 else pc 0) ∧
      t.getReg .x10 = W n ∧ t.getReg .x14 = W (addr b d n) ∧
      RegsPreserved changes s t ∧ ∀ y, t.getMem y = s.getMem y := by
  have sub : W (n+1) + 18446744073709551615#64 = W n := by
    rw [W,BitVec.ofNat_add,BitVec.add_assoc,show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 from rfl,BitVec.add_zero]
  refine ⟨_,symRun_sound read (CodeAt.sub codeAt_SG_scan 1 5 (by decide)) s hp ?_,?_,?_,?_,
    SymState.regsPreserved rfl _ _,SymState.memEq_of_nil rfl _ _⟩
  all_goals ev [read.res,x10,x11,x12,x13,W,sub,bv_ofNat_mul,bv_ofNat_add,bne_iff_ne]
  · exact av8 valid.1 valid.2
  · rw [ite_not]; rfl

theorem absent (hp : s.pc = pc 8) (x10 : s.getReg .x10 = 0#64) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      Output t b d none ∧ RegsPreserved changes s t ∧ ∀ y, t.getMem y = s.getMem y :=
  ⟨_,symRun_sound miss (CodeAt.sub codeAt_SG_scan 8 2 (by decide)) s hp trivial,rfl,
    ⟨x10,rfl⟩,SymState.regsPreserved rfl _ _,SymState.memEq_of_nil rfl _ _⟩

theorem present (hp : s.pc = pc 6) (x10 : s.getReg .x10 = W n)
    (x14 : s.getReg .x14 = W (addr b d n)) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      Output t b d (some n) ∧ RegsPreserved changes s t ∧ ∀ y, t.getMem y = s.getMem y := by
  refine ⟨_,symRun_sound found (CodeAt.sub codeAt_SG_scan 6 2 (by decide)) s hp trivial,rfl,
    ⟨?_,x14⟩,SymState.regsPreserved rfl _ _,SymState.memEq_of_nil rfl _ _⟩
  ev [found.res,x10,W,bv_ofNat_add]

theorem scan_eq {addr' : Nat → Nat} (h : ∀ i, addr b d i = addr' i)
    (m : ∀ y, t.getMem y = s.getMem y) :
    scan t (addr b d) key n = scan s addr' key n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : cell t (addr b d n) = cell s (addr' n) := by rw [h]; exact m _
    simp only [scan,ih,e]

theorem loop (h : Input s b d n key) (hn : n ≤ REJ_CAP+1)
    (valid : ∀ i < n, addr b d i % 8 = 0 ∧ addr b d i + 8 ≤ 2^24) :
    ∃ t k c, k ≤ 6*n+3 ∧ c ≤ 9*n+3 ∧ Steps signImage s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ Output t b d (scan s (addr b d) key n) ∧
      RegsPreserved changes s t ∧ ∀ y, t.getMem y = s.getMem y := by
  induction n generalizing s
  all_goals
    obtain ⟨u,z,pu,r,m⟩ := first h hn
    have r0 : RegsPreserved changes s u := fun x _ => r x
  case zero =>
    rw [if_pos rfl] at pu
    obtain ⟨v,y,pv,out,rv,mv⟩ := absent (b := b) (d := d) pu ((r _).trans h.count)
    rw [r] at pv
    exact ⟨v,3,3,le_rfl,le_rfl,z.trans y,pv,out,r0.trans rv (fun _ x => x) (fun _ x => x),
      fun a => (mv a).trans (m a)⟩
  case succ n ih =>
    rw [if_neg (by omega)] at pu
    obtain ⟨v,y,pv,v10,v14,rv,mv⟩ := probe pu ((r _).trans h.count)
      ((r _).trans h.base) ((r _).trans h.stride) ((r _).trans h.keyReg) (valid n (by omega))
    have R := r0.trans rv (c := changes) (fun _ x => x) (fun _ x => x)
    have M : ∀ a, v.getMem a = s.getMem a := fun a => (mv a).trans (m a)
    have eq : cell u (addr b d n) = cell s (addr b d n) := m _
    rw [eq] at pv
    rw [scan]
    by_cases e : cell s (addr b d n) = key
    · rw [if_pos e] at pv ⊢
      obtain ⟨w,j,pw,out,rw',mw⟩ := present pv v10 v14
      rw [R _ (by decide)] at pw
      exact ⟨w,8,11,by omega,by omega,(z.trans y).trans j,pw,out,
        R.trans rw' (fun _ x => x) (fun _ x => x),fun a => (mw a).trans (M a)⟩
    rw [if_neg e] at pv ⊢
    obtain ⟨w,k,c,hk,hc,j,pw,out,rw',mw⟩ := ih
      ⟨pv,v10,(R _ (by decide)).trans h.base,(R _ (by decide)).trans h.stride,
        (R _ (by decide)).trans h.keyReg⟩ (by omega) (fun i hi => valid i (by omega))
    rw [R _ (by decide)] at pw
    rw [scan_eq (addr' := addr b d) (fun _ => rfl) M] at out
    exact ⟨w,6+k,9+c,by omega,by omega,(z.trans y).trans j,pw,out,
      R.trans rw' (fun _ x => x) (fun _ x => x),fun a => (mw a).trans (M a)⟩

theorem index_lt {i : Nat} {f : Nat → Nat} (h : scan s f key n = some i) : i < n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [scan] at h
    split at h
    · cases h; omega
    · have := ih h; omega

variable {cache : PrefixCache}

/-- The returned key is the same one as the ideal newest-first lookup,
including when a later attempt has inserted a duplicate. -/
theorem lookup_run {l tree : Nat} (c : PrefixAt s n cache) (hl : l < 3) (hn : (wins l cache.wins).length ≤ REJ_CAP)
    (ht : tree < 2^64) (h : Input s (recordAt l 0) 0x21000
      (cell s (0x740000+8*l)).toNat (W tree)) :
    ∃ t k j, k ≤ 153 ∧ j ≤ 228 ∧ Steps signImage s k j t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved changes s t ∧
      (∀ y, t.getMem y = s.getMem y) ∧
      match cache.wins.lookup (l,tree) with
      | none => t.getReg .x10 = 0#64 ∧ t.getReg .x14 = 0#64
      | some w => ∃ i, i < (wins l cache.wins).length ∧ WinAt s l i tree w ∧
          t.getReg .x10 = W (i+1) ∧ t.getReg .x14 = W (recordAt l i) := by
  have hm := (c.win l hl).2.1
  unfold REJ_CAP at hn
  have count : (cell s (0x740000+8*l)).toNat ≤ (wins l cache.wins).length := by
    rw [hm,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have eq : ∀ i, addr (recordAt l 0) 0x21000 i = recordAt l i := by
    intro i; unfold addr recordAt base; omega
  obtain ⟨t,k,j,hk,hj,z,pt,out,r,m⟩ := loop h (by unfold REJ_CAP; omega)
    (by intro i hi; rw [eq]; unfold recordAt base; omega)
  rw [scan_eq eq (s := s) (fun _ => rfl)] at out
  have ok := c.lookup hl ht
  refine ⟨t,k,j,by omega,by omega,z,pt,r,m,?_⟩
  generalize he : scan s (recordAt l) (W tree) (cell s (0x740000+8*l)).toNat = res at out ok
  generalize cache.wins.lookup (l,tree) = ans at ok ⊢
  cases res with
  | none =>
    cases ans <;> simp only [Found] at ok
    all_goals exact out
  | some i =>
    cases ans with
    | none => contradiction
    | some w =>
      exact ⟨i,lt_of_lt_of_le (index_lt he) count,ok,out.1,by rw [← eq]; exact out.2⟩

theorem bad_run {a count k : Nat} {xs : List Nat} (hk : k < 2^64)
    (ha : a = 0x740100 ∨ a = 0x740200) (len : xs.length ≤ REJ_CAP)
    (num : cell s count = W xs.length) (list : BadList s a xs)
    (h : Input s a 8 (cell s count).toNat (W k)) :
    ∃ t i j, i ≤ 153 ∧ j ≤ 228 ∧ Steps signImage s i j t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved changes s t ∧
      (∀ y, t.getMem y = s.getMem y) ∧ (t.getReg .x10 ≠ 0#64 ↔ xs.contains k = true) := by
  unfold REJ_CAP at len
  rw [num,W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at h
  obtain ⟨t,i,j,hi,hj,z,pt,out,r,m⟩ := loop h (by unfold REJ_CAP; omega)
    (by intro i hi; unfold addr; omega)
  have eq : ∀ i, addr a 8 i = a+8*i := by intro i; unfold addr; omega
  rw [scan_eq eq (s := s) (fun _ => rfl)] at out
  refine ⟨t,i,j,by omega,by omega,z,pt,r,m,?_⟩
  rw [← bad_scan hk _ list]
  cases e : scan s (fun i => a+8*i) (W k) xs.length with
  | none => rw [e] at out; simp [out.1]
  | some u =>
    rw [e] at out
    have := index_lt e
    have ne := mt (ofNat_inj (a := u+1) (b := 0) (by omega) (by decide)).mp (by omega)
    simp only [out.1,Option.isSome_some,iff_true]
    exact ne

/-! ### Cold VM (`ColdSteps`) lift for `Retry.Probe` -/

section Cold

open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe

theorem first_cold (h : Input s b d n key) (hn : n ≤ REJ_CAP+1) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = (if n = 0 then pc 8 else pc 1) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ y, t.getMem y = s.getMem y := by
  refine ⟨_,symRun_cold_sound check (CodeAt.sub codeAt_SG_scan 0 1 (by decide)) s h.start trivial (by decide) (by decide),?_,fun r => by cases r <;> rfl,fun _ => rfl⟩
  ev [check.res,h.count,W,beq_iff_eq]
  unfold REJ_CAP at hn
  by_cases e : n = 0
  · subst n; rfl
  · rw [if_neg e, if_neg (by exact fun hh => e ((ofNat_inj (a := n) (b := 0) (by omega) (by decide)).mp hh))]

theorem probe_cold (hp : s.pc = pc 1) (x10 : s.getReg .x10 = W (n+1)) (x11 : s.getReg .x11 = W b)
    (x12 : s.getReg .x12 = W d) (x13 : s.getReg .x13 = key)
    (valid : addr b d n % 8 = 0 ∧ addr b d n + 8 ≤ 0xfd0000) :
    ∃ t, ColdSteps s 5 8 t ∧ t.pc = (if cell s (addr b d n) = key then pc 6 else pc 0) ∧
      t.getReg .x10 = W n ∧ t.getReg .x14 = W (addr b d n) ∧
      RegsPreserved changes s t ∧ ∀ y, t.getMem y = s.getMem y := by
  have sub : W (n+1) + 18446744073709551615#64 = W n := by
    rw [W,BitVec.ofNat_add,BitVec.add_assoc,show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 from rfl,BitVec.add_zero]
  refine ⟨_,symRun_cold_sound read (CodeAt.sub codeAt_SG_scan 1 5 (by decide)) s hp ?_ (by decide) (by decide),?_,?_,?_,
    SymState.regsPreserved rfl _ _,SymState.memEq_of_nil rfl _ _⟩
  · evS [read.res,x10,x11,x12,x13,W,sub,bv_ofNat_mul,bv_ofNat_add]
    exact sav8Lo valid.1 valid.2
  all_goals ev [read.res,x10,x11,x12,x13,W,sub,bv_ofNat_mul,bv_ofNat_add,bne_iff_ne]
  · rw [ite_not]; rfl

theorem absent_cold (hp : s.pc = pc 8) (x10 : s.getReg .x10 = 0#64) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      Output t b d none ∧ RegsPreserved changes s t ∧ ∀ y, t.getMem y = s.getMem y :=
  ⟨_,symRun_cold_sound miss (CodeAt.sub codeAt_SG_scan 8 2 (by decide)) s hp trivial (by decide) (by decide),rfl,
    ⟨x10,rfl⟩,SymState.regsPreserved rfl _ _,SymState.memEq_of_nil rfl _ _⟩

theorem present_cold (hp : s.pc = pc 6) (x10 : s.getReg .x10 = W n)
    (x14 : s.getReg .x14 = W (addr b d n)) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      Output t b d (some n) ∧ RegsPreserved changes s t ∧ ∀ y, t.getMem y = s.getMem y := by
  refine ⟨_,symRun_cold_sound found (CodeAt.sub codeAt_SG_scan 6 2 (by decide)) s hp trivial (by decide) (by decide),rfl,
    ⟨?_,x14⟩,SymState.regsPreserved rfl _ _,SymState.memEq_of_nil rfl _ _⟩
  ev [found.res,x10,W,bv_ofNat_add]

theorem loop_cold (h : Input s b d n key) (hn : n ≤ REJ_CAP+1)
    (valid : ∀ i < n, addr b d i % 8 = 0 ∧ addr b d i + 8 ≤ 0xfd0000) :
    ∃ t k c, k ≤ 6*n+3 ∧ c ≤ 9*n+3 ∧ ColdSteps s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ Output t b d (scan s (addr b d) key n) ∧
      RegsPreserved changes s t ∧ ∀ y, t.getMem y = s.getMem y := by
  induction n generalizing s
  all_goals
    obtain ⟨u,z,pu,r,m⟩ := first_cold h hn
    have r0 : RegsPreserved changes s u := fun x _ => r x
  case zero =>
    rw [if_pos rfl] at pu
    obtain ⟨v,y,pv,out,rv,mv⟩ := absent_cold (b := b) (d := d) pu ((r _).trans h.count)
    rw [r] at pv
    exact ⟨v,3,3,le_rfl,le_rfl,z.trans y,pv,out,r0.trans rv (fun _ x => x) (fun _ x => x),
      fun a => (mv a).trans (m a)⟩
  case succ n ih =>
    rw [if_neg (by omega)] at pu
    obtain ⟨v,y,pv,v10,v14,rv,mv⟩ := probe_cold pu ((r _).trans h.count)
      ((r _).trans h.base) ((r _).trans h.stride) ((r _).trans h.keyReg) (valid n (by omega))
    have R := r0.trans rv (c := changes) (fun _ x => x) (fun _ x => x)
    have M : ∀ a, v.getMem a = s.getMem a := fun a => (mv a).trans (m a)
    have eq : cell u (addr b d n) = cell s (addr b d n) := m _
    rw [eq] at pv
    rw [scan]
    by_cases e : cell s (addr b d n) = key
    · rw [if_pos e] at pv ⊢
      obtain ⟨w,j,pw,out,rw',mw⟩ := present_cold pv v10 v14
      rw [R _ (by decide)] at pw
      exact ⟨w,8,11,by omega,by omega,(z.trans y).trans j,pw,out,
        R.trans rw' (fun _ x => x) (fun _ x => x),fun a => (mw a).trans (M a)⟩
    rw [if_neg e] at pv ⊢
    obtain ⟨w,k,c,hk,hc,j,pw,out,rw',mw⟩ := ih
      ⟨pv,v10,(R _ (by decide)).trans h.base,(R _ (by decide)).trans h.stride,
        (R _ (by decide)).trans h.keyReg⟩ (by omega) (fun i hi => valid i (by omega))
    rw [R _ (by decide)] at pw
    rw [scan_eq (addr' := addr b d) (fun _ => rfl) M] at out
    exact ⟨w,6+k,9+c,by omega,by omega,(z.trans y).trans j,pw,out,
      R.trans rw' (fun _ x => x) (fun _ x => x),fun a => (mw a).trans (M a)⟩

theorem lookup_run_cold {l tree : Nat} (c : PrefixAt s n cache) (hl : l < 3) (hn : (wins l cache.wins).length ≤ REJ_CAP)
    (ht : tree < 2^64) (h : Input s (recordAt l 0) 0x21000
      (cell s (0x740000+8*l)).toNat (W tree)) :
    ∃ t k j, k ≤ 153 ∧ j ≤ 228 ∧ ColdSteps s k j t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved changes s t ∧
      (∀ y, t.getMem y = s.getMem y) ∧
      match cache.wins.lookup (l,tree) with
      | none => t.getReg .x10 = 0#64 ∧ t.getReg .x14 = 0#64
      | some w => ∃ i, i < (wins l cache.wins).length ∧ WinAt s l i tree w ∧
          t.getReg .x10 = W (i+1) ∧ t.getReg .x14 = W (recordAt l i) := by
  have hm := (c.win l hl).2.1
  unfold REJ_CAP at hn
  have count : (cell s (0x740000+8*l)).toNat ≤ (wins l cache.wins).length := by
    rw [hm,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have eq : ∀ i, addr (recordAt l 0) 0x21000 i = recordAt l i := by
    intro i; unfold addr recordAt base; omega
  obtain ⟨t,k,j,hk,hj,z,pt,out,r,m⟩ := loop_cold h (by unfold REJ_CAP; omega)
    (by intro i hi; rw [eq]; unfold recordAt base; omega)
  rw [scan_eq eq (s := s) (fun _ => rfl)] at out
  have ok := c.lookup hl ht
  refine ⟨t,k,j,by omega,by omega,z,pt,r,m,?_⟩
  generalize he : scan s (recordAt l) (W tree) (cell s (0x740000+8*l)).toNat = res at out ok
  generalize cache.wins.lookup (l,tree) = ans at ok ⊢
  cases res with
  | none =>
    cases ans <;> simp only [Found] at ok
    all_goals exact out
  | some i =>
    cases ans with
    | none => contradiction
    | some w =>
      exact ⟨i,lt_of_lt_of_le (index_lt he) count,ok,out.1,by rw [← eq]; exact out.2⟩

theorem bad_run_cold {a count k : Nat} {xs : List Nat} (hk : k < 2^64)
    (ha : a = 0x740100 ∨ a = 0x740200) (len : xs.length ≤ REJ_CAP)
    (num : cell s count = W xs.length) (list : BadList s a xs)
    (h : Input s a 8 (cell s count).toNat (W k)) :
    ∃ t i j, i ≤ 153 ∧ j ≤ 228 ∧ ColdSteps s i j t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved changes s t ∧
      (∀ y, t.getMem y = s.getMem y) ∧ (t.getReg .x10 ≠ 0#64 ↔ xs.contains k = true) := by
  unfold REJ_CAP at len
  rw [num,W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at h
  obtain ⟨t,i,j,hi,hj,z,pt,out,r,m⟩ := loop_cold h (by unfold REJ_CAP; omega)
    (by intro i hi; unfold addr; omega)
  have eq : ∀ i, addr a 8 i = a+8*i := by intro i; unfold addr; omega
  rw [scan_eq eq (s := s) (fun _ => rfl)] at out
  refine ⟨t,i,j,by omega,by omega,z,pt,r,m,?_⟩
  rw [← bad_scan hk _ list]
  cases e : scan s (fun i => a+8*i) (W k) xs.length with
  | none => rw [e] at out; simp [out.1]
  | some u =>
    rw [e] at out
    have := index_lt e
    have ne := mt (ofNat_inj (a := u+1) (b := 0) (by omega) (by decide)).mp (by omega)
    simp only [out.1,Option.isSome_some,iff_true]
    exact ne

end Cold

end
end ShrincsGolfCandidate.S2769.Machine.Retry.Probe
