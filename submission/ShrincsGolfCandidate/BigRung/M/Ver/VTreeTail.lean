import ShrincsGolfCandidate.BigRung.M.Ver.VTreeBlocks
import ShrincsGolfCandidate.BigRung.M.Ver.VLAYERAux

namespace ShrincsGolfCandidate.BigRung.M.Ver.VTREE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Rv (Reaches RegsPreserved Frame NB read128)

private abbrev dw := BitVec.ofNat 64

private theorem arrange (level vertex idx tag : Word) :
    ((level ||| vertex) ||| (idx ||| tag)) = (((tag ||| vertex) ||| level) ||| idx) := by
  rw [BitVec.or_comm idx tag, ← BitVec.or_assoc, BitVec.or_comm (level ||| vertex) tag,
    BitVec.or_comm level vertex, ← BitVec.or_assoc]

theorem forest_node_word (idx level vertex : ℕ) (hi : idx < 2 ^ 39) (he : level < 8) (hv : vertex < 512) :
    (CLIMB.word (bor (shl (dw idx) 24) 11) 20 8 level vertex).toNat = Spec.fnodeWord idx level vertex := by
  have hn : (dw idx).toNat = idx := VLAYER.toNat_ofNat_lt (by omega)
  have en : (dw level).toNat = level := VLAYER.toNat_ofNat_lt (by omega)
  have vn : (dw vertex).toNat = vertex := VLAYER.toNat_ofNat_lt (by omega)
  have low : (11#64 ||| (dw vertex <<< 8)).toNat = 11 + vertex * 256 := by
    rw [VLAYER.or_shl _ _ _ (by decide) (by rw [vn]; omega), vn]; rfl
  have mid : ((11#64 ||| (dw vertex <<< 8)) ||| (dw level <<< 20)).toNat =
      11 + vertex * 256 + level * 2 ^ 20 := by
    rw [VLAYER.or_shl _ _ _ (by rw [low]; omega) (by rw [en]; omega), low, en]
  have perm : CLIMB.word (bor (shl (dw idx) 24) 11) 20 8 level vertex =
      (((11#64 ||| (dw vertex <<< 8)) ||| (dw level <<< 20)) ||| (dw idx <<< 24)) := by
    change ((dw level <<< (20 : ℕ) ||| dw vertex <<< (8 : ℕ)) ||| (dw idx <<< (24 : ℕ) ||| 11#64)) = _
    exact arrange _ _ _ _
  rw [perm, VLAYER.or_shl _ _ _ (by rw [mid]; omega) (by rw [hn]; omega), mid, hn]
  unfold Spec.fnodeWord Spec.wordAF; omega

def pathBase (tree : ℕ) := 2240 + 288 * tree

structure PathPre (tree idx child : ℕ) (path : List (BitVec 128)) (s : MachineState) : Prop where
  treeBound : tree < 4
  indexBound : idx < 2 ^ 39
  childBound : child < 128
  indexWord : s.getMem 1280 = dw idx
  globalIndex : s.getReg .x18 = dw (128 * tree + child)
  cursor : s.getReg .x14 = dw (pathBase tree)
  siblings : ∀ level < 7, read128 s (dw (pathBase tree + 16 * level)) = path.getD level 0
  zero0 : s.getMem 232 = 0
  zero1 : s.getMem 240 = 0
  zero2 : s.getMem 248 = 0
  raEven : (s.getReg .x1).toNat % 2 = 0

def pathClobbers : List Reg := [.x3,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x17,
  .x22,.x23,.x24,.x25,.x26,.x27,.x28,.x31]

def climbProg (idx tree child : ℕ) (path : List (BitVec 128)) (s : MachineState) :=
  Spec.climb (Spec.fnodeWord idx) (128 * tree + child) path 0 (read128 s 200) 7

structure PathPost (entry : Word) (H : Hash) (idx tree child : ℕ) (path : List (BitVec 128))
    (s out : MachineState) : Prop where
  pc : out.pc = s.getReg .x1
  gp : out.getReg .x3 = entry + 396
  root : read128 out 200 = Spec.eval H (climbProg idx tree child path s)
  frame : Frame s out (NB.sub 0 40)
  regs : RegsPreserved s out pathClobbers

theorem finish {image : Image} (B : Blocks image) (H : Hash) (idx tree child : ℕ) (path : List (BitVec 128))
    (s : MachineState) (pc : s.pc = B.entry + 360) (p : PathPre tree idx child path s) :
    ∃ out k c, k ≤ 215 ∧ c ≤ 1118 ∧ Reaches H image s out k c (Spec.qtrace H (climbProg idx tree child path s)) ∧
      PathPost B.entry H idx tree child path s out := by
  obtain ⟨call, step, dest, regs, mem⟩ := B.path s pc trivial
  have link : call.getReg .x3 = B.entry + 396 := regs _ (by decide)
  have h10 : call.getReg .x10 = bor (shl (dw idx) 24) 11 := by
    have h : call.getReg .x10 = bor (shl (s.getMem 1280) 24) 11 := regs _ (by decide)
    rwa [p.indexWord] at h
  have h13 : call.getReg .x13 = 20 := regs _ (by decide)
  have h14 : call.getReg .x14 = 8 := regs _ (by decide)
  have h15 : call.getReg .x15 = dw (pathBase tree) := (regs _ (by decide)).trans p.cursor
  have ht := p.treeBound
  have hc := p.childBound
  have hpa : (call.getReg .x15).toNat = pathBase tree := by rw [h15, VLAYER.toNat_ofNat_lt (by unfold pathBase; omega)]
  have hg : CLIMB.pos call = 128 * tree + child := by
    have eq : call.getReg .x11 = s.getReg .x18 := regs _ (by decide)
    rw [CLIMB.pos, eq, p.globalIndex, VLAYER.toNat_ofNat_lt (by omega)]
  have height : CLIMB.hgt call = 7 := by
    have eq : call.getReg .x12 = 7 := regs _ (by decide)
    rw [CLIMB.hgt, eq]; rfl
  have sameMem : ∀ addr, call.getMem addr = s.getMem addr := mem
  have reads : ∀ addr, read128 call addr = read128 s addr := by intro addr; simp only [read128, sameMem]
  have cp : CLIMB.Pre (Spec.fnodeWord idx) path call := by
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro level _ upper; rw [h10, h13, h14, hg]
      exact forest_node_word _ _ _ p.indexBound (by omega) ((Nat.div_le_self _ _).trans_lt (by omega))
    · rw [hpa, pathBase]; omega
    · rw [hpa, pathBase]; omega
    · rw [hpa, pathBase, height]; change _ ≤ 2 ^ 24; omega
    · intro level upper
      rw [reads, CLIMB.pathAddr, h15, ← BitVec.ofNat_add]
      exact p.siblings _ (by omega)
    · rw [sameMem]; exact p.zero0
    · rw [sameMem]; exact p.zero1
    · rw [sameMem]; exact p.zero2
    · rw [link]; exact B.even 396 (by decide)
  obtain ⟨back, rc, backPC, result⟩ := CLIMB.contract B.climb H _ _ call dest cp
  rw [link] at backPC
  have ret := Reaches.of_steps (H := H) (ShrincsGolfCandidate.BigRung.Rv.Steps.ret (B.ret back backPC))
  have go := ((Reaches.of_steps (H := H) step).trans rc).trans ret
  have costK := CLIMB.steps_le call
  have costC := CLIMB.cycles_le call
  have ra : back.getReg .x1 = s.getReg .x1 := (result.regs _ (by decide)).trans (regs _ (by decide))
  refine ⟨_,_,_, by omega, by omega, go.of_eq rfl rfl ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.nil_append, List.append_nil, climbProg, hg, height, reads]
  · change back.getReg .x1 &&& ~~~1#64 = _
    rw [ra]; exact ShrincsGolfCandidate.BigRung.Rv.and_not_one_of_even p.raEven
  · exact (result.regs .x3 (by decide)).trans link
  · change read128 back 200 = _
    simpa only [hg, height, reads, climbProg] using result.node
  · intro addr ha; exact (result.frame addr ha).trans (sameMem _)
  · intro reg hr
    have cr : reg ∉ CLIMB.clobbers := by cases reg <;> first | decide | exact absurd (by decide) hr
    apply (result.regs _ cr).trans
    cases reg <;> first | exact absurd (by decide) hr | exact regs _ (by decide)

end ShrincsGolfCandidate.BigRung.M.Ver.VTREE

#print axioms ShrincsGolfCandidate.BigRung.M.Ver.VTREE.finish
