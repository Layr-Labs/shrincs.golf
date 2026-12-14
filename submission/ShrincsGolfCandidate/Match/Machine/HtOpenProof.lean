import ShrincsGolfCandidate.Match.Machine.OpenCold

section E1HtOpenRead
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

abbrev W (n : Nat) := BitVec.ofNat 64 n
abbrev pc (n : Nat) := SG_PC_sg_pad + W (4*n)
abbrev cut (i n : Nat) := (CODE_sg_pad.drop i).take n

theorem block {i n : Nat} {r : Result} (b : symRun {} (cut i n) (pc i) 60 = some r)
    (len : i + n ≤ CODE_sg_pad.length) (hp : s.pc = pc i) (h : r.obligsSafe s)
    (hc : symRunConstSafe {} (cut i n) (pc i) 60 SymState.init = true := by decide)
    (hcold : coldRangeBool (pc i) (cut i n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound b (CodeAt.sub codeAt_SG_sg_pad i n len) s hp h hc hcold

theorem pushSteps (i n : Nat) {r : Result} (b : symRun {} (HtS.hoC i n) (HtS.hoP i) 60 = some r)
    (len : i + n ≤ CODE_ht_open3.length) (s : MachineState) (hp : s.pc = HtS.hoP i) (h : r.obligsSafe s)
    (hc : symRunConstSafe {} (HtS.hoC i n) (HtS.hoP i) 60 SymState.init = true := by decide)
    (hcold : coldRangeBool (HtS.hoP i) (HtS.hoC i n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound b (CodeAt.sub codeAt_SG_ht_open3 i n len) s hp h hc hcold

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
    ∃ u, ColdSteps s 6 6 u ∧ u.pc = pc 32 ∧ u.getReg .x5 = W (42-d) ∧ Fr callerClob [] s u := by
  refine ⟨_, block digit (by decide) hp ?_, rfl, ?_, frR rfl rfl _⟩
  · ev [Result.obligsSafe,Oblig.allSafe,Oblig.holdsSafe,digit.res,h9,W,shl_nat,bv_ofNat_add]
    exact safe8 (by omega) (by omega) (by omega)
  · ev [Result.obligsSafe,Oblig.allSafe,Oblig.holdsSafe,digit.res,h9,W,shl_nat,bv_ofNat_add]
    have eq : i * 8 + 4704 = 4704 + 8*i := by omega
    rw [eq, BitVec.ofNat_add]
    change 42#64 - s.getMem (ADDR_WOTS_DIGS + W (8*i)) = _
    rw [w]
    exact (digits _ hd).1

theorem loadArgs (hl : lf < htN 3) (hi : i < 22) (hd : d < 43) (hp : s.pc = pc 32)
    (h5 : s.getReg .x5 = W d) (h8 : s.getReg .x8 = W (base lf i)) (h9 : s.getReg .x9 = W i)
    (h18 : s.getReg .x18 = hdr lf) (cache : SparseCacheAt s t3) :
    ∃ u, ColdSteps s 11 11 u ∧ u.pc = pc 43 ∧
      ChainArgs u 3 0 lf i (8*(d/8)) (d%8) (val t3 lf i (d/8)) ∧ Fr callerClob [] s u := by
  change lf < 412 at hl
  have node := nd_iff.mp (cache.nodes lf hl i hi (d/8) (by omega))
  obtain ⟨_, rem, floor⟩ := digits d hd
  refine ⟨_, block load (by decide) hp ?_, rfl, ⟨⟨?_,?_,?_⟩,?_,rfl,?_,?_,rfl⟩, frR rfl rfl _⟩
  all_goals ev [Result.obligsSafe,Oblig.allSafe,Oblig.holdsSafe,load.res,h5,h8,h9,h18,rem,floor,W,shl_nat,bv_ofNat_add,base,SparseAt.addr]
  · refine ⟨?_,?_,?_⟩ <;> exact safe8 (by omega) (by omega) (by omega)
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

shrincs_block checkB := symRun {} (cut 14 2) (pc 14) 60
shrincs_block copyB := symRun {} (cut 16 10) (pc 16) 60
shrincs_block saveB := symRun {} (cut 44 8) (pc 44) 60

theorem checkRun (hi : i < 22) (hp : s.pc = pc 14) (h9 : s.getReg .x9 = W i) :
    ∃ u, ColdSteps s 2 2 u ∧ u.pc = (if i < 19 then pc 16 else pc 26) ∧ Fr callerClob [] s u := by
  refine ⟨_,block checkB (by decide) hp trivial,?_,frR rfl rfl _⟩
  ev [Result.obligsSafe,Oblig.allSafe,Oblig.holdsSafe,checkB.res,h9,W,ult_nat (show i < 2^64 by omega) (show 19 < 2^64 by decide)]
  interval_cases i <;> decide

abbrev endR (i : Nat) := (0x1610+16*i,0x1620+16*i)
def Half (s : MachineState) (j : Nat) (x : Node) :=
  s.getMem (W (0x1610+16*j)) = nodeLo0 x ∧ s.getMem (W (0x1618+16*j)) = nodeLo1 x

theorem copyRun {x : Node} (hi : i < 19) (hl : lf < htN 3) (hp : s.pc = pc 16)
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
  refine ⟨_,block copyB (by decide) hp ?_,rfl,⟨SymState.regsPreserved rfl _ _,?_⟩,⟨?_,?_⟩,?_⟩
  · ev [Result.obligsSafe,Oblig.allSafe,Oblig.holdsSafe,copyB.res,h8,h9,W,shl_nat,bv_ofNat_add,base,SparseAt.addr]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> exact safe8 (by omega) (by omega) (by omega)
  · apply SymState.memEqOutside s _
    intro kv hkv y hy
    simp only [copyB.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
    have := hy _ List.mem_cons_self
    rcases hkv with rfl | rfl <;> ev [Result.obligsSafe,Oblig.allSafe,Oblig.holdsSafe,h9,W,shl_nat,bv_ofNat_add] <;> rintro rfl <;>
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
    ∃ u, ColdSteps s 8 8 u ∧ u.pc = nextPc (i+1) ∧
      u.getReg .x8 = W (base lf (i+1)) ∧ u.getReg .x9 = W (i+1) ∧ u.getReg .x19 = W (dest (i+1)) ∧
      Nd u (dest i) x ∧ Fr (.x8 :: .x9 :: .x19 :: callerClob) [putR i] s u := by
  have hm := store3 (s := s) (t := saveB.res.toState s) (a := dest i) (nd := x) (fun _ => rfl)
    (by rw [destEq]; omega) (by ev [Result.obligsSafe,Oblig.allSafe,Oblig.holdsSafe,h19,W,bv_ofNat_add,Nat.add_zero]) (by ev [Result.obligsSafe,Oblig.allSafe,Oblig.holdsSafe,h19,W,bv_ofNat_add])
    (by ev [Result.obligsSafe,Oblig.allSafe,Oblig.holdsSafe,h19,W,bv_ofNat_add]) h.1 h.2.1 h.2.2
  refine ⟨_,block saveB (by decide) hp ?_,?_,?_,?_,?_,hm.1,SymState.regsPreserved rfl _ _,hm.2⟩
  · ev [Result.obligsSafe,Oblig.allSafe,Oblig.holdsSafe,saveB.res,h19,W,bv_ofNat_add,destEq]
    refine ⟨?_,?_,?_⟩ <;> exact safe8 (by omega) (by omega) (by omega)
  · ev [Result.obligsSafe,Oblig.allSafe,Oblig.holdsSafe,saveB.res,h9,W,bv_ofNat_add,ult_nat (show i+1 < 2^64 by omega) (show 22 < 2^64 by decide),decide_eq_true_eq,nextPc]
  · ev [Result.obligsSafe,Oblig.allSafe,Oblig.holdsSafe,saveB.res,h8,W,bv_ofNat_add,base,SparseAt.addr]; congr 1
  · ev [Result.obligsSafe,Oblig.allSafe,Oblig.holdsSafe,saveB.res,h9,W,bv_ofNat_add]
  · ev [Result.obligsSafe,Oblig.allSafe,Oblig.holdsSafe,saveB.res,h19,W,bv_ofNat_add,destEq]; congr 1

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
    ∃ u k, k ≤ 12 ∧ ColdSteps s k k u ∧ u.pc = pc 26 ∧ Fr (.x24 :: callerClob) [(0x1610,0x1750)] s u ∧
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

shrincs_block jumpFold := symRun {} (cut 43 1) (pc 43) 60

theorem callRun (hi : i < 22) (hd : d < 43) (hp : s.pc = pc 43)
    (args : ChainArgs s 3 0 lf i (8*(d/8)) (d%8) (val t3 lf i (d/8)))
    (pre : TreeT.FoldPre s 3 0 i (ends t3 lf)) :
    GuestRun s (chain t3 lf i d) (780 + if i = 19 then 4176 else 0) 7 (ResultAt t3 lf i s) := by
  have sj := block jumpFold (by decide) hp trivial
  let g := jumpFold.res.toState s
  have gp : g.pc = SG_PC_run_fold := rfl
  have sp1 : g.getReg .x1 = pc 44 := rfl
  have rg : RegsPreserved [.x1] s g := SymState.regsPreserved rfl _ _
  have hm : ∀ a, g.getMem a = s.getMem a := fun _ => rfl
  have hAg : ChainArgs g 3 0 lf i (8*(d/8)) (d%8) (val t3 lf i (d/8)) :=
    ⟨⟨(rg .x10 (by decide)).trans args.node.1, (rg .x11 (by decide)).trans args.node.2.1, (rg .x12 (by decide)).trans args.node.2.2⟩,
     (rg .x13 (by decide)).trans args.hdr, (rg .x14 (by decide)).trans args.tree,
     (rg .x15 (by decide)).trans args.st, (rg .x16 (by decide)).trans args.n, (rg .x17 (by decide)).trans args.z⟩
  refine GuestRun.mono (K := 30 * 1 + (750 + if i = 19 then 4176 else 0)) (B := 7) ?_ (by split_ifs <;> decide) le_rfl (fun _ _ h => h)
  refine GuestRun.steps (t := g) (k := 1) (c := 1) sj le_rfl ?_
  unfold chain TreeT.runM
  by_cases h0 : i < foldA 3
  · rw [if_pos h0]
    refine (SgNat.hyb_run_fold_low g gp 3 0 lf i (8*(d/8)) (d%8) (val t3 lf i (d/8)) (by decide) h0 (by change _ ≤ 42; omega) hAg).conseq
      (by have hne : i ≠ 19 := (by change i < 19 at h0; omega); rw [if_neg hne]; omega) ?_
    rintro t res k ⟨hnd, ⟨hp', hr', hm'⟩, hc'⟩ _
    exact ⟨⟨hp'.trans (by rw [sp1]; decide), hnd,
      ⟨(rg.mono (by decide)).trans (hr'.mono (by decide)) (fun _ h => h) (fun _ h => h),
       fun z hz => (hm' z (fun r hr => hz r (by simp [callR] at hr ⊢; tauto))).trans (hm z)⟩,
      fun h => absurd h (by change i < 19 at h0; omega)⟩,
      by have := hc'.1; split_ifs <;> omega, by have := hc'.2; omega⟩
  · rw [if_neg h0]
    have pre' := pre.keep (rs := []) (by decide) (rg .x24 (by decide)) (fun a _ => hm a) (by simp)
    obtain ⟨p1, p2⟩ := pre' (by omega)
    have hrun := SgNat.hyb_run_fold_high g gp 3 0 lf i (8*(d/8)) (d%8) (val t3 lf i (d/8)) (ends t3 lf) (by decide) (by omega) hi (by change _ ≤ 42; omega) p1 hAg p2
    have hOv : SgNat.foldVmOv 3 i = 549 + if i = 19 then 4176 else 0 := by
      unfold SgNat.foldVmOv; change (if i = 19 then 4725 else 549) = _; split_ifs <;> rfl
    rw [hOv] at hrun
    refine hrun.conseq (by split_ifs <;> omega) ?_
    rintro t res k ⟨hnd, hpb, ⟨hp', hr', hm'⟩, hc'⟩ _
    exact ⟨⟨hp'.trans (by rw [sp1]; decide), hnd,
      ⟨(rg.mono (by decide)).trans (hr'.mono (by decide)) (fun _ h => h) (fun _ h => h), fun z hz => (hm' z hz).trans (hm z)⟩,
      fun _ => hpb⟩,
      by have := hc'.1; omega, by have := hc'.2; omega⟩

theorem resumeRun (hi : i < 22) (hd : d < 43) (hl : lf < htN 3) (hp : s.pc = pc 26)
    (cache : SparseCacheAt s t3) (w : s.getMem (ADDR_WOTS_DIGS + W (8*i)) = W d)
    (h8 : s.getReg .x8 = W (base lf i)) (h9 : s.getReg .x9 = W i)
    (h18 : s.getReg .x18 = hdr lf) (pre : TreeT.FoldPre s 3 0 i (ends t3 lf)) :
    GuestRun s (chain t3 lf i (42-d)) (1290 + if i = 19 then 4176 else 0) 7 (ResultAt t3 lf i s) := by
  obtain ⟨t,a,p,h5,f⟩ := getDigit hi hd hp h9 w
  have ct : SparseCacheAt t t3 := cache.frame fun a _ => f.2 a (by simp)
  obtain ⟨u,b,q,args,g⟩ := loadArgs hl hi (by omega) p h5 ((f.1 _ (by decide)).trans h8)
    ((f.1 _ (by decide)).trans h9) ((f.1 _ (by decide)).trans h18) ct
  have fg := f.trans g
  have run := callRun hi (by omega) q args (pre.keep (by decide) (fg.1 _ (by decide)) fg.2 (by simp))
  refine (GuestRun.steps (a.trans b) le_rfl run).mono (by split_ifs <;> omega) le_rfl ?_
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
    GuestRun u (chain t3 lf i (42-ds.getD i 0)) (1890 + if i = 19 then 4176 else 0) 7 (fun w x => Inv s t3 lf (i+1) (xs ++ [x]) w) := by
  have cu : SparseCacheAt u t3 := cache.frame fun a ha => h.fr.2 a (by simp [loopR]; omega)
  obtain ⟨t,k,hk,a,p,f,pre,low⟩ := prep hi hl cu (by rw [h.hp,nextPc,if_pos hi]) h.h8 h.h9 h.prior
  have f1 := h.fr.trans (f.weaken (by decide) (by simp [FtsOwn.Sub,loopR]))
  have ct : SparseCacheAt t t3 := cache.frame fun a ha => f1.2 a (by simp [loopR]; omega)
  have dig := HtS.wdigs_frame f1.2 digits (by decide) (by decide)
  have r := resumeRun hi hd hl p ct (dig i hi) ((f.1 _ (by decide)).trans h.h8)
    ((f.1 _ (by decide)).trans h.h9) ((f1.1 _ (by decide)).trans h18) pre
  refine GuestRun.mono (K := 30*k+(1290 + if i = 19 then 4176 else 0)+30*8) (B := 7) ?_ (by split_ifs <;> omega) le_rfl (fun _ _ h => h)
  refine GuestRun.andThen (c := 8) (GuestRun.steps a le_rfl r) ?_
  rintro v x ⟨pv,nd,g,pair⟩
  have f2 := f1.trans (g.weaken (by decide) (by simp [FtsOwn.Sub,callR,loopR]))
  obtain ⟨w,b,pw,w8,w9,w19,nw,y⟩ := saveRun hi pv
    ((g.1 _ (by decide)).trans ((f.1 _ (by decide)).trans h.h8))
    ((g.1 _ (by decide)).trans ((f.1 _ (by decide)).trans h.h9))
    ((g.1 _ (by decide)).trans ((f.1 _ (by decide)).trans h.h19)) nd
  have sub : FtsOwn.Sub [putR i] loopR := by
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨(0x2de0,0x30a0),by decide,by simp [putR,destEq] <;> omega,by simp [putR,destEq]; omega⟩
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

private theorem GuestRun.seq1 {α : Type} {f : Nat → OracleComp HashSpec α} {n sp E K B : Nat}
    (Inv : Nat → List α → MachineState → Prop)
    (h : ∀ i as u, i < n → as.length = i → Inv i as u → GuestRun u (f i) (K + if i = sp then E else 0) B fun t a => Inv (i + 1) (as ++ [a]) t)
    (h0 : Inv 0 [] s) :
    GuestRun s (seqM f n 0) (n * K + E) (n * B) fun t as => as.length = n ∧ Inv n as t := by
  have key : ∀ m i as u, i + m = n → as.length = i → Inv i as u →
      GuestRun u (seqM f m i) (m * K + if i ≤ sp then E else 0) (m * B) fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t := by
    intro m
    induction m with
    | zero => intro i as u hi hl hI; obtain rfl : i = n := by omega
              exact (GuestRun.ret (by simpa using ⟨hl, hI⟩)).mono (Nat.zero_le _) (Nat.zero_le _) fun _ _ h => h
    | succ m ih =>
      intro i as u hi hl hI
      have h1 := GuestRun.bind (h i as u (by omega) hl hI) (f := fun a => seqM f m (i + 1) >>= fun bs => pure (a :: bs))
        (K' := m * K + if i + 1 ≤ sp then E else 0) (B' := m * B)
        (Q := fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t) fun t a ha => by
          have h2 := GuestRun.bind (ih (i + 1) (as ++ [a]) t (by omega) (by simp [hl]) ha) (f := fun bs => pure (a :: bs)) (K' := 0) (B' := 0)
            (Q := fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t) fun t bs hb => GuestRun.ret (by simpa using hb)
          simpa only [Nat.add_zero] using h2
      exact h1.mono (by rw [Nat.succ_mul]; split_ifs <;> omega) (by rw [Nat.succ_mul]; omega) fun _ _ h => h
  exact (key n 0 [] s (by omega) rfl h0).mono (by split_ifs <;> omega) le_rfl fun _ _ h => by simpa using h

theorem loopRun {ds : List Nat} (cache : SparseCacheAt s t3) (hl : lf < htN 3)
    (digits : WDigs s ds (htL 3)) (hd : ∀ c, ds.getD c 0 < htW 3)
    (hp : s.pc = pc 14) (h8 : s.getReg .x8 = W (base lf 0)) (h9 : s.getReg .x9 = 0#64)
    (h18 : s.getReg .x18 = hdr lf) (h19 : s.getReg .x19 = W (dest 0))
    (h24 : s.getReg .x24 = 0#64) (pad : Half s 19 0) :
    GuestRun s (Sparse.openM lf (t3.cache.getD lf []) ds) (22 * 1890 + 4176) (22*7)
      fun u xs => xs.length = 22 ∧ Inv s t3 lf 22 xs u := by
  rw [openEq]
  refine GuestRun.seq1 (sp := 19) (E := 4176) (K := 1890) (B := 7) (Inv s t3 lf) (fun i xs u hi len inv => step cache hl digits (hd i) h18 hi len inv)
    ⟨hp,h8,h9,h19,Fr.refl _ _ _,?_,fun j hj => by omega⟩
  rw [Prior,if_pos (by decide)]
  exact ⟨fun j hj => by omega,pad,h24⟩

end ShrincsGolfCandidate.S2769.Machine.Open3

end E1HtOpenLoop

section FoldHtOpenFrame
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


private theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h' => by
  have := congrArg BitVec.toNat h'; rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this; exact h this

private theorem memOne {s t : MachineState} {lo hi : Nat} (hhi : hi < 2 ^ 64) (h : ∀ a : Word, (∀ n : Nat, lo ≤ n → n < hi → a ≠ BitVec.ofNat 64 n) → t.getMem a = s.getMem a) :
    MemEqOutside [(lo, hi)] s t := fun a ha => h a (by rintro n h1 h2 rfl; have := ha _ List.mem_cons_self; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp only at this; omega)

variable {F : Nat}
shrincs_block down := symRun {} (HtS.hoC 0 1) (HtS.hoP 0) 60
shrincs_block pushA := symRun {} (HtS.hoC 1 3) (HtS.hoP 1) 60
shrincs_block pushB := symRun {} (HtS.hoC 4 3) (HtS.hoP 4) 60
shrincs_block pushEnd := symRun {} (HtS.hoC 7 2) (HtS.hoP 7) 60
shrincs_block initA := symRun {} (cut 0 9) (pc 0) 60
shrincs_block initB := symRun {} (cut 9 5) (pc 9) 60
shrincs_block popB := symRun {} (cut 52 8) (pc 52) 60

structure Saved (s : MachineState) (F : Nat) (u : MachineState) : Prop where
  ra : u.getMem (W F) = s.getReg .x1
  r8 : u.getMem (W (F+8)) = s.getReg .x8
  r9 : u.getMem (W (F+16)) = s.getReg .x9
  r18 : u.getMem (W (F+24)) = s.getReg .x18
  r19 : u.getMem (W (F+32)) = s.getReg .x19
  r24 : u.getMem (W (F+40)) = s.getReg .x24

private theorem pushA_run (hp : s.pc = HtS.hoP 1) (h8 : F%8 = 0) (hm : F+48 ≤ 2^24) (safeF : 0xfe0000 ≤ F) (x2 : s.getReg .x2 = W F) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = HtS.hoP 4 ∧ Fr [] [(F+0,F+24)] s t ∧
      t.getMem (W (F+0)) = s.getReg .x1 ∧ t.getMem (W (F+8)) = s.getReg .x8 ∧ t.getMem (W (F+16)) = s.getReg .x9 := by
  have q : ∀ i j : Nat, i < 48 → j < 48 → i ≠ j → W (F+i) ≠ W (F+j) :=
    fun i j hi hj h => ofNat_ne (by omega) (by omega) (by omega)
  have q0 : ∀ j : Nat, 0 < j → j < 48 → W F ≠ W (F+j) :=
    fun j h0 hj => ofNat_ne (by omega) (by omega) (by omega)
  have qq : ∀ j : Nat, 0 < j → j < 48 → W (F+j) ≠ W F := fun j h0 hj => (q0 j h0 hj).symm
  refine ⟨_,pushSteps 1 3 pushA (by decide) s hp ?_,rfl,⟨SymState.regsPreserved rfl _ _,memOne (by omega) fun z hz => ?_⟩,?_,?_,?_⟩
  · ev [Result.obligsSafe,Oblig.allSafe,Oblig.holdsSafe,pushA.res,x2,W,bv_ofNat_add]
    exact ⟨safe8 (by omega) (by omega) (by omega),safe8 (by omega) (by omega) (by omega),safe8 (by omega) (by omega) (by omega)⟩
  · simp only [Result.toState_getMem,pushA.res,memEval,Addr.eval,E.eval,x2,bv_ofNat_add,Nat.add_zero]
    iterate 3 rw [if_neg (hz _ (by omega) (by omega))]
  all_goals
    unfold W at q q0 qq x2
    simp only [W,Result.toState_getMem,pushA.res,memEval,Addr.eval,E.eval,x2,bv_ofNat_add,Nat.add_zero]
    simp [q,q0,qq]

private theorem pushB_run (hp : s.pc = HtS.hoP 4) (h8 : F%8 = 0) (hm : F+48 ≤ 2^24) (safeF : 0xfe0000 ≤ F) (x2 : s.getReg .x2 = W F) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = HtS.hoP 7 ∧ Fr [] [(F+24,F+48)] s t ∧
      t.getMem (W (F+24)) = s.getReg .x18 ∧ t.getMem (W (F+32)) = s.getReg .x19 ∧ t.getMem (W (F+40)) = s.getReg .x24 := by
  have q : ∀ i j : Nat, i < 48 → j < 48 → i ≠ j → W (F+i) ≠ W (F+j) :=
    fun i j hi hj h => ofNat_ne (by omega) (by omega) (by omega)
  have q0 : ∀ j : Nat, 0 < j → j < 48 → W F ≠ W (F+j) :=
    fun j h0 hj => ofNat_ne (by omega) (by omega) (by omega)
  have qq : ∀ j : Nat, 0 < j → j < 48 → W (F+j) ≠ W F := fun j h0 hj => (q0 j h0 hj).symm
  refine ⟨_,pushSteps 4 3 pushB (by decide) s hp ?_,rfl,⟨SymState.regsPreserved rfl _ _,memOne (by omega) fun z hz => ?_⟩,?_,?_,?_⟩
  · ev [Result.obligsSafe,Oblig.allSafe,Oblig.holdsSafe,pushB.res,x2,W,bv_ofNat_add]
    exact ⟨safe8 (by omega) (by omega) (by omega),safe8 (by omega) (by omega) (by omega),safe8 (by omega) (by omega) (by omega)⟩
  · simp only [Result.toState_getMem,pushB.res,memEval,Addr.eval,E.eval,x2,bv_ofNat_add,Nat.add_zero]
    iterate 3 rw [if_neg (hz _ (by omega) (by omega))]
  all_goals
    unfold W at q q0 qq x2
    simp only [W,Result.toState_getMem,pushB.res,memEval,Addr.eval,E.eval,x2,bv_ofNat_add,Nat.add_zero]
    simp [q,q0,qq]

private theorem pushEnd_run (hp : s.pc = HtS.hoP 7) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = pc 0 ∧ Fr [.x19] [] s t ∧ t.getReg .x19 = s.getReg .x11 := by
  refine ⟨_,pushSteps 7 2 pushEnd (by decide) s hp trivial,by ev [Result.obligsSafe,Oblig.allSafe,Oblig.holdsSafe,pushEnd.res]; decide,frR rfl rfl _,?_⟩
  ev [Result.obligsSafe,Oblig.allSafe,Oblig.holdsSafe,pushEnd.res,BitVec.add_zero]

theorem pushRun (hp : s.pc = SG_PC_ht_open3) (h8 : F%8 = 0) (hm : F+48 ≤ 2^24) (safeF : 0xfe0000 ≤ F) (sp : s.getReg .x2 = W (F+48)) :
    ∃ t, ColdSteps s 9 9 t ∧ t.pc = pc 0 ∧ t.getReg .x2 = W F ∧ t.getReg .x19 = s.getReg .x11 ∧
      Saved s F t ∧ Fr [.x2,.x19] [(F,F+48)] s t := by
  have a : ColdSteps s 1 1 (down.res.toState s) := pushSteps 0 1 down (by decide) s hp trivial
  have x2 : (down.res.toState s).getReg .x2 = W F := by
    ev [Result.obligsSafe,Oblig.allSafe,Oblig.holdsSafe,down.res,sp,W]
    rw [BitVec.ofNat_add,BitVec.add_assoc,
      show BitVec.ofNat 64 48 + 18446744073709551568#64 = 0#64 by decide,BitVec.add_zero]
  have r : RegsPreserved [.x2] s (down.res.toState s) := SymState.regsPreserved rfl _ _
  have m : ∀ a, (down.res.toState s).getMem a = s.getMem a := fun _ => rfl
  have p : (down.res.toState s).pc = HtS.hoP 1 := rfl
  generalize down.res.toState s = u at *
  obtain ⟨v,b,pb,fb,b1,b8,b9⟩ := pushA_run p h8 hm (by omega) x2
  obtain ⟨w,c,pc',fc,c18,c19,c24⟩ := pushB_run pb h8 hm (by omega) ((fb.1 _ (by decide)).trans x2)
  obtain ⟨t,d,pd,fd,t19⟩ := pushEnd_run pc'
  have k : ∀ i < 24, t.getMem (W (F+i)) = v.getMem (W (F+i)) := by
    intro i hi
    rw [fd.2 _ (by simp), fc.2 _ (by simp [W]; omega)]
  have l : ∀ r ≠ Reg.x2, v.getReg r = s.getReg r := fun z hz =>
    (fb.1 _ (by simp)).trans (r _ (by simpa using hz))
  refine ⟨t,((a.trans b).trans c).trans d,pd,?_,?_,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [fd.1 _ (by decide),fc.1 _ (by decide),fb.1 _ (by decide),x2]
  · rw [t19,fc.1 _ (by decide),l _ (by decide)]
  · exact (k 0 (by decide)).trans (b1.trans (r _ (by decide)))
  · exact (k 8 (by decide)).trans (b8.trans (r _ (by decide)))
  · exact (k 16 (by decide)).trans (b9.trans (r _ (by decide)))
  · exact (fd.2 _ (by simp)).trans (c18.trans (l _ (by decide)))
  · exact (fd.2 _ (by simp)).trans (c19.trans (l _ (by decide)))
  · exact (fd.2 _ (by simp)).trans (c24.trans (l _ (by decide)))
  · exact by
      intro z hz
      simp at hz
      rw [fd.1 z (by simp; tauto),fc.1 z (by simp),fb.1 z (by simp),r z (by simp; tauto)]
  · intro y hy
    simp at hy
    rw [fd.2 _ (by simp),fc.2 _ (by simp; omega),fb.2 _ (by simp; omega),m]

abbrev initC := Reg.x18 :: .x8 :: .x9 :: .x24 :: callerClob
private theorem initA_run (hp : s.pc = pc 0) (h10 : s.getReg .x10 = W lf) :
    ∃ t, ColdSteps s 9 15 t ∧ t.pc = pc 9 ∧ t.getReg .x8 = W (base lf 0) ∧
      t.getReg .x18 = hdr lf ∧ Fr initC [] s t := by
  refine ⟨_,block initA (by decide) hp trivial,rfl,?_,?_,frR rfl rfl _⟩
  · ev [Result.obligsSafe,Oblig.allSafe,Oblig.holdsSafe,initA.res,h10,W,base,SparseAt.addr,bv_ofNat_mul,bv_ofNat_add]
    congr 1
    omega
  · ev [Result.obligsSafe,Oblig.allSafe,Oblig.holdsSafe,initA.res,h10,hdr,W]
    rw [BitVec.or_comm]

private theorem initB_run (hp : s.pc = pc 9) :
    ∃ t, ColdSteps s 5 5 t ∧ t.pc = pc 14 ∧ t.getReg .x9 = 0#64 ∧ t.getReg .x24 = 0#64 ∧
      Half t 19 0 ∧ Fr (.x9 :: .x24 :: callerClob) [(0x1600,0x1780)] s t := by
  refine ⟨_,block initB (by decide) hp (by simp [Result.obligsSafe,initB.res,Oblig.allSafe,Oblig.holdsSafe] <;> decide),rfl,rfl,rfl,⟨rfl,rfl⟩,SymState.regsPreserved rfl _ _,?_⟩
  · apply SymState.memEqOutside s _
    intro kv hkv y hy
    simp only [initB.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
    have := hy _ List.mem_cons_self
    rcases hkv with rfl | rfl <;> rintro rfl <;> simp only [Addr.eval,BitVec.toNat_ofNat] at this <;> omega

theorem initRun (hp : s.pc = pc 0) (h10 : s.getReg .x10 = W lf) :
    ∃ t, ColdSteps s 14 20 t ∧ t.pc = pc 14 ∧ t.getReg .x8 = W (base lf 0) ∧ t.getReg .x9 = 0#64 ∧
      t.getReg .x18 = hdr lf ∧ t.getReg .x24 = 0#64 ∧ Half t 19 0 ∧ Fr initC [(0x1600,0x1780)] s t := by
  obtain ⟨u,a,p,x8,x18,f⟩ := initA_run hp h10
  obtain ⟨t,b,q,x9,x24,pad,g⟩ := initB_run p
  exact ⟨t,a.trans b,q,(g.1 _ (by decide)).trans x8,x9,(g.1 _ (by decide)).trans x18,x24,pad,
    f.1.trans g.1 (by decide) (by decide),fun y hy => (g.2 y hy).trans (f.2 _ (by simp))⟩

abbrev popC := [Reg.x1,.x2,.x8,.x9,.x18,.x19,.x24]
theorem popRun (hp : u.pc = pc 52) (h8 : F%8 = 0) (hm : F+48 ≤ 2^24) (safeF : 0xfe0000 ≤ F) (sp : u.getReg .x2 = W F)
    (h : Saved s F u) (h2 : s.getReg .x2 = W (F+48)) :
    ∃ t, ColdSteps u 8 8 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ r ∈ popC, t.getReg r = s.getReg r) ∧ Fr (.x5 :: popC) [] u t := by
  have sa := block popB (by decide) hp (by
    ev [Result.obligsSafe,Oblig.allSafe,Oblig.holdsSafe,popB.res,sp,W,bv_ofNat_add]
    repeat' apply And.intro
    all_goals exact safe8 (by omega) (by omega) (by omega))
  refine ⟨_,sa,?_,?_,frR rfl rfl _⟩
  · ev [Result.obligsSafe,Oblig.allSafe,Oblig.holdsSafe,popB.res,Result.toState_getMem,memEval,sp,bv_ofNat_add,Nat.add_zero,h.ra]; rfl
  · simp only [popC,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    ev [Result.obligsSafe,Oblig.allSafe,Oblig.holdsSafe,popB.res,Result.toState_getMem,memEval,sp,bv_ofNat_add,Nat.add_zero,h.ra,h.r8,h.r9,h.r18,h.r19,h.r24,h2,and_true]

end ShrincsGolfCandidate.S2769.Machine.Open3
end FoldHtOpenFrame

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

def SparseOpenSpecHyb : Prop :=
  ∀ (s : MachineState) (t3 : Scheme.Top) (lf : Nat) (ds : List Nat), s.pc = SG_PC_ht_open3 →
    lf < htN 3 → SparseCacheAt s t3 → (∀ c, ds.getD c 0 < htW 3) → WDigs s ds (htL 3) →
    StackOK s 160 → 0xfe0000 + 160 ≤ (s.getReg .x2).toNat →
    s.getReg .x10 = BitVec.ofNat 64 lf → s.getReg .x11 = BitVec.ofNat 64 (slotA (1 + htChainOff 3)) →
    HybRun s (Sparse.openM lf (t3.cache.getD lf []) ds) 47000 (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (slotA (1 + htChainOff 3), slotA 133), stk s 160] ∧
      (∀ c < htL 3, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff 3 + c))) (r.getD c 0)) ∧ Cost c 47000 154)

theorem open_run : SparseOpenSpecHyb := by
  intro s t3 lf ds hp hl cache hd wd stack lo x10 x11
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
  refine HybRun.conseq (GuestRun.andThen (c := 8) (Q := fun v xs =>
    Ret s v callerClob (loopR ++ [stk s 160]) ∧ ∀ i < htL 3, Nd v (dest i) (xs.getD i 0))
    (GuestRun.steps (a.trans b) (by decide) run) ?_) (by decide) ?_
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
  · rintro v xs c ⟨⟨ret,out⟩,cost,bl⟩ _
    exact ⟨ret,fun i hi => nd_iff.mpr (out i hi),by omega,bl⟩

end ShrincsGolfCandidate.S2769.Machine.Open3
end FoldHtOpenProof
