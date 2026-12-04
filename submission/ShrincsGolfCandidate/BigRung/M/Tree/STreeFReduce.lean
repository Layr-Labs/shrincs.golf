import ShrincsGolfCandidate.BigRung.M.Tree.STreeFChild
import ShrincsGolfCandidate.BigRung.M.Tree.ReduceContract

namespace ShrincsGolfCandidate.BigRung.M.Tree.STREEF

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv (Steps)
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches RegsPreserved SIG read128)

def Params.node (p : Params) (e y : ℕ) := fnodeWord p.idx e (p.tree.val*128/2^e+y)
def Params.nodes (p : Params) (H : Hash) := (List.range 128).map fun c => (eval H (p.leaf c)).1
def Params.path (p : Params) := p.slots + 176
def Params.prog (p : Params) := forestTree frozen p.sk p.idx p.tree.val p.sel.val (some (frozen.unrankCodeword p.rank))

theorem prog_parts (p : Params) (H : Hash) :
    qtrace H p.prog = qtrace H (p.leaves 128) ++ qtrace H (climbAll p.node 0 7 (p.nodes H)) ∧
    eval H p.prog = ((REDUCE.lev H p.node (p.nodes H) 7).getD 0 0, (eval H (p.leaf p.sel.val)).2,
      (List.range 7).map fun e => (REDUCE.lev H p.node (p.nodes H) e).getD ((p.sel.val/2^e) ^^^ 1) 0) := by
  have keys : (eval H (p.leaves 128)).map Prod.fst = p.nodes H := by simp only [Params.leaves,eval_mapM,List.map_map]; rfl
  have selected : ((eval H (p.leaves 128)).getD p.sel.val (0,[])).2 = (eval H (p.leaf p.sel.val)).2 := by
    rw [Params.leaves,eval_mapM,REDUCE.rangeAt _ _ p.sel.isLt]
  have levels := (REDUCE.climbAll_spec H p.node (p.nodes H) 7 0).2
  simp only [Nat.zero_add] at levels
  change eval H (climbAll p.node 0 7 (p.nodes H)) = _ at levels
  change qtrace H (tree p.leaf 7 p.node p.sel.val) = _ ∧ eval H (tree p.leaf 7 p.node p.sel.val) = _
  simp only [tree,qtrace_bind,eval_bind,qtrace_pure,eval_pure,List.append_nil]
  change qtrace H (p.leaves 128) ++ qtrace H (climbAll p.node 0 7 ((eval H (p.leaves 128)).map Prod.fst)) = _ ∧
    (((eval H (climbAll p.node 0 7 ((eval H (p.leaves 128)).map Prod.fst))).getD 7 []).getD 0 0,
       ((eval H (p.leaves 128)).getD p.sel.val (0,[])).2, (List.range 7).map fun e =>
         ((eval H (climbAll p.node 0 7 ((eval H (p.leaves 128)).map Prod.fst))).getD e []).getD ((p.sel.val/2^e) ^^^ 1) 0) = _
  rw [keys,selected,levels,REDUCE.rangeAt _ _ (by decide : 7 < 7+1)]
  refine ⟨rfl,?_⟩; congr 2

theorem nodeLayout (idx g e y : ℕ) (hi : idx < 2^39) (hg : g < 512) (he : e < 8) (hy : y < 128) :
    (((((word64 g >>> e)+word64 y) <<< 8) ||| (word64 e <<< 20)) ||| ((word64 idx <<< 24) ||| 11)).toNat =
      fnodeWord idx e (g/2^e+y) := by
  have gd := Nat.div_le_self g (2^e)
  have num : ((word64 g >>> e)+word64 y).toNat = g/2^e+y := by
    rw [BitVec.toNat_add,BitVec.toNat_ushiftRight,toNat_ofNat_lt (by omega),Nat.shiftRight_eq_div_pow,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have yy : ((((word64 g >>> e)+word64 y) <<< 8)).toNat = (g/2^e+y)*256 := by rw [shl_toNat _ _ (by rw [num]; omega),num]; rfl
  have ee : (word64 e <<< 20).toNat = e*2^20 := by rw [shl_toNat _ _ (by rw [toNat_ofNat_lt (by omega)]; omega),toNat_ofNat_lt (by omega)]
  have ii : (word64 idx <<< 24).toNat = idx*2^24 := by rw [shl_toNat _ _ (by rw [toNat_ofNat_lt (by omega)]; omega),toNat_ofNat_lt (by omega)]
  have reorder (x y z : Word) : ((x ||| y) ||| (z ||| 11)) = z ||| (y ||| (x ||| 11)) := by ac_rfl
  rw [reorder]
  have low : (((((word64 g >>> e)+word64 y) <<< 8) ||| 11)).toNat = (g/2^e+y)*256+11 := by
    rw [or_toNat _ _ 8 (by rw [yy]; omega) (by decide),yy]; rfl
  have mid : ((word64 e <<< 20) ||| ((((word64 g >>> e)+word64 y) <<< 8) ||| 11)).toNat = e*2^20+((g/2^e+y)*256+11) := by
    rw [or_toNat _ _ 20 (by rw [ee]; omega) (by rw [low]; omega),ee,low]
  rw [or_toNat _ _ 24 (by rw [ii]; omega) (by rw [mid]; omega),ii,mid]; unfold fnodeWord wordAF; omega

theorem pathVal (p : Params) : (word64 p.path).toNat = p.path := toNat_ofNat_lt (by have := p.tree.isLt; unfold Params.path Params.slots; omega)

structure RedArgs (p : Params) (v : MachineState) : Prop where
  height : REDUCE.hh v = 7
  selected : REDUCE.sel v = p.sel.val
  ptr : v.getReg .x13 = word64 p.path
  base : v.getReg .x14 = word64 (p.tree.val*128)
  tag : v.getReg .x15 = (word64 p.idx <<< 24) ||| 11
  se : v.getReg .x16 = 20
  sy : v.getReg .x17 = 8

theorem RedArgs.nonzero {p : Params} {v : MachineState} (a : RedArgs p v) : v.getReg .x13 ≠ 0 := by
  rw [a.ptr]; intro eq; have h := pathVal p; rw [eq] at h; change 0 = p.slots+176 at h; omega

theorem RedArgs.pre {p : Params} {v : MachineState} (a : RedArgs p v) (idx : p.idx < 2^39)
    (z : ∀ j < 3, v.getMem (word64 (232+8*j)) = 0) (link : (v.getReg .x4).toNat % 2 = 0) : REDUCE.Pre p.node v := by
  refine ⟨by rw [a.height]; decide,?_,z 0 (by decide),z 1 (by decide),z 2 (by decide),?_,link⟩
  · intro e y _ he hy; rw [a.height] at he hy
    have pow : 2^(7-e) ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le 7 e)
    rw [REDUCE.mword,a.base,a.se,a.sy,a.tag]; apply nodeLayout _ _ _ _ idx (by have := p.tree.isLt; omega) (by omega) (by omega)
  · intro _; rw [a.ptr,pathVal,a.height,a.selected]; have := p.tree.isLt; have := p.sel.isLt
    unfold Params.path Params.slots; exact ⟨by omega,by omega,by omega,by omega⟩

theorem redSetup {image : Image} (B : Blocks image) (H : Hash) (p : Params) (origin t : MachineState)
    (pre : Pre p origin) (head : Head B H p origin t 128) : ∃ v, Steps image t 10 10 v ∧ v.pc = B.reduce.entry ∧
      v.getReg .x4 = B.entry+156 ∧ RedArgs p v ∧ REDUCE.Pre p.node v ∧ REDUCE.leavesOf v = p.nodes H ∧
      RegsPreserved t v treeClobbers ∧ ∀ x, v.getMem x = t.getMem x := by
  obtain ⟨v,st,pc,link,height,sel,ptr,base,tag,se,sy,regs,mm⟩ := B.setup t (by simpa only [if_true] using head.pc)
  have input := input_of_frame (Nat.le_refl _) head.frame
  have idx : t.getMem 1280 = word64 p.idx := (input _ (by unfold Scratch; decide) (by unfold Prefix; decide) (by decide)).trans pre.idx
  have args : RedArgs p v := by
    refine ⟨by rw [REDUCE.hh,height]; rfl,by rw [REDUCE.sel,sel,head.sel,toNat_ofNat_lt (by have := p.sel.isLt; omega)],
      ?_,base.trans head.base,by rw [tag,idx],se,sy⟩
    rw [ptr,head.slot]; exact (BitVec.ofNat_add ..).symm
  have z (j : ℕ) (hj : j < 3) : v.getMem (word64 (232+8*j)) = 0 := by
    have addr : (word64 (232+8*j)).toNat = 232+8*j := toNat_ofNat_lt (by omega)
    rw [mm,input _ (by unfold Scratch; omega) (by unfold Prefix; omega) (by change ¬ (2048 ≤ _ ∧ _ < 5360); omega),pre.nb j hj]
  refine ⟨v,st,pc.trans B.reduce_at.symm,link,args,args.pre pre.idxBound z (by rw [link]; exact B.evenReduce),?_,growRegs regs (by decide),mm⟩
  rw [REDUCE.leavesOf,args.height]; apply List.map_congr_left; intro j hj
  exact (REDUCE.agrees128 mm _).trans (head.keys j (List.mem_range.mp hj))

end ShrincsGolfCandidate.BigRung.M.Tree.STREEF

#print axioms ShrincsGolfCandidate.BigRung.M.Tree.STREEF.redSetup
