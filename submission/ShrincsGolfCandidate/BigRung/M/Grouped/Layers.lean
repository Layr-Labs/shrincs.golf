import ShrincsGolfCandidate.BigRung.M.Grouped.VLayerSpec
import ShrincsGolfCandidate.BigRung.M.Ver.StartLayers

namespace ShrincsGolfCandidate.BigRung.M.Grouped.Layers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open Spec (frozen partsOf SigFlat Prog)
open Rv (read128 Reaches)
open Ver Ver.Start

/-- The grouped inner layer's query trace and frame, used by the existing start loop. -/
def LayerStep {im : Riscv.Image} (B : Start.Blocks im) (H : Hash) : Prop :=
  ∀ (j : Fin 4) (s : MachineState), s.pc = B.vlayer.entry → VLAYER.Pre j s →
    VLAYER.ctrOf s j %106=0 → VLAYER.ctrOf s j < 2^23 →
    ∃ t k c, Reaches H im s t k c (Spec.qtrace H (vlayerProg s j)) ∧
      k ≤ 30000 ∧ c ≤ 118000 ∧ t.pc = s.getReg .x1 ∧ VLayerPost H j s t

private theorem keep_layer {v : Inputs} {s t : MachineState} {H : Hash} {i : Fin 4}
    (h : Keep v s) (p : VLayerPost H i s t) : Keep v t := by
  apply h.move (p.regs _ (by decide)) _ ⟨p.z176,p.z184⟩
  intro a ha
  apply p.frame
  change ¬((320 ≤ a.toNat ∧ a.toNat < 352) ∨ (192 ≤ a.toNat ∧ a.toNat < 232) ∨
    (128 ≤ a.toNat ∧ a.toNat < 192) ∨ (832 ≤ a.toNat ∧ a.toNat < 1232) ∨ (1352 ≤ a.toNat ∧ a.toNat < 1384))
  unfold Static at ha; omega

private theorem ctr_eq {s : MachineState} {flat : SigFlat} (h : Sig.Fields s flat) (i : Fin 4) :
    VLAYER.ctrOf s i = Spec.layerCounter flat i :=
  (Sig.fieldAt_eq_tailField ..).trans (h.counter i)

def oneLayer (flat : SigFlat) (idx : Nat) (i : Fin 4) (node : BitVec 128) :
    Prog (Option (Nat × BitVec 128)) := do
  let L := frozen.layer i
  let q := idx/2^frozen.off i
  match ← Spec.search (Spec.layerInput i q node) (Spec.decodeDigits L)
      (GroupedSpec.base ((partsOf flat).ctrs.getD i.val 0)) 106 with
  | none => pure none
  | some (ctr,digits) =>
    let next ← GroupedSpec.layerRoot L i q digits ((partsOf flat).lparts.getD i.val ([],[]))
    pure (some (ctr,next))

theorem layer_eq {s : MachineState} {flat : SigFlat} {idx : ℕ} (h : Sig.Fields s flat)
    (hi : (s.getMem 1280).toNat = idx) (i : Fin 4) (ha : Spec.layerCounter flat i %106=0) :
    vlayerProg s i = oneLayer flat idx i (read128 s 200) := by
  have ofst := (show ∀ u : Fin 4, Spec.offset u = frozen.off u from by decide) i
  have cb : GroupedSpec.base ((partsOf flat).ctrs.getD i.val 0) = VLAYER.ctrOf s i := by
    rw [ctr_eq h i]
    change GroupedSpec.base ((List.ofFn (Spec.layerCounter flat)).getD i.val 0) = _
    rw [getD_fn,GroupedSpec.base]; omega
  rw [vlayerProg,oneLayer,VLAYER.qOf,hi,ofst,cb,← h.parts]
  simp only [Sig.memoryParts,getD_fn,VLAYER.valsOf,VLAYER.pathOf,VLAYER.map_range_ofFn]
  rfl

def inspectTop (pk : PublicKey) : Option (List Nat × BitVec 128) → Prog Bool
  | none => pure false
  | some (_,node) => pure (node == pk)

def layerRest (flat : SigFlat) (idx : Nat) (pk : PublicKey) (i : Nat) (node : BitVec 128) (n : Nat) : Prog Bool :=
  GroupedSpec.scanLayers idx (partsOf flat) i node n >>= inspectTop pk

theorem layerRest_succ (flat : SigFlat) (idx : ℕ) (pk : PublicKey) (i : Fin 4) (node : BitVec 128) (n : ℕ) :
    layerRest flat idx pk i node (n+1) = oneLayer flat idx i node >>= fun o => match o with
      | none => pure false | some (_,x) => layerRest flat idx pk (i+1) x n := by
  unfold layerRest oneLayer
  rw [GroupedSpec.scanLayers]
  simp only [bind_assoc]
  congr 1
  funext trial; cases trial with
  | none => simp [inspectTop]
  | some obj =>
    obtain ⟨c,digits⟩ := obj
    simp only [bind_assoc]
    congr 1
    funext u
    simp only [pure_bind]
    congr 1
    funext result
    cases result with
    | none => simp [inspectTop]
    | some q => rcases q with ⟨_,_⟩; simp [inspectTop]

variable {im : Riscv.Image} (B : Start.Blocks im) (H : Hash) {v : Inputs}

theorem layers_run (inner : LayerStep B H) (flat : SigFlat) (hu : Spec.unpack v.sig = some flat) (base : ∀ j : Fin 4, Spec.layerCounter flat j % 106 = 0)
    (idx : ℕ) (hi : idx < 2 ^ 39)
    (n i : ℕ) (sz : i + n = 4) (s : MachineState) (hs : Keep v s) (hidx : (s.getMem 1280).toNat = idx)
    (pc : s.pc = if n = 0 then B.entry + 236 else B.entry + 212) (ix : s.getReg .x8 = W i) :
    Finish B H s (118006 * n + 9) (layerRest flat idx v.pk i (read128 s 200) n) := by
  induction n generalizing i s with
  | zero =>
    simpa [layerRest, GroupedSpec.scanLayers, inspectTop] using compare_pk B H s (by simpa using pc) hs
  | succ n ih =>
    let j : Fin 4 := ⟨i, by omega⟩
    obtain ⟨a, sa, pca, ax, al, ai, am⟩ := B.layer s (by simpa using pc)
    have ka := hs.same am
    have ia : (a.getMem 1280).toNat = idx := by rw [am.2, hidx]
    have pre := ka.preLayer j (ax.trans ix) (ia ▸ hi) (by rw [al]; exact B.even 220 (by decide))
    have ctr := ctr_eq (ka.fields hu) j
    have hbase : VLAYER.ctrOf a j %106 = 0 := ctr ▸ base j
    have hbound : VLAYER.ctrOf a j < 2^23 := by
      rw [ctr,Spec.layerCounter,(show ∀ u : Fin 4, (Spec.layer u).counterBits = 23 from by decide) j]
      exact (flat.tail.extractLsb' (Spec.layerCounterOffset j.val) 23).isLt
    obtain ⟨u, k, c, r, hk, hc, pcu, post⟩ := inner j a pca pre hbase hbound
    have memnode : read128 a 200 = read128 s 200 := by unfold read128; rw [am.2, am.2]
    have equiv := (layer_eq (ka.fields hu) ia j (base j)).trans (congrArg (oneLayer flat idx j) memnode)
    have run : Run H im s u 118002 (Spec.qtrace H (oneLayer flat idx j (read128 s 200))) := by
      rw [← equiv]; exact ⟨_, _, (Rv.Reaches.of_steps sa).trans r, by omega, by omega⟩
    have ku := keep_layer ka post
    have ui : u.getReg .x8 = W i := (post.regs _ (by decide)).trans (ai.trans ix)
    have uid : (u.getMem 1280).toNat = idx := by rw [post.frame _ (by unfold VLAYER.Writes; decide)]; exact ia
    rw [al] at pcu
    have branch := B.verdict u pcu
    have ret := post.res
    rw [equiv] at ret
    rw [show i = j.val from rfl, layerRest_succ]
    apply Finish.le (b := 118002 + (4 + (118006*n + 9))) _ (by omega)
    apply Finish.bind run
    cases ev : Spec.eval H (oneLayer flat idx j (read128 s 200)) with
    | none =>
      rw [ev] at ret
      rw [if_pos (show u.getReg .x10 ≠ u.getReg .x0 by rw [ret]; exact (by decide : (1 : Word) ≠ 0))] at branch
      exact (Finish.pre (Run.steps branch) (finish_no B rfl)).le (by omega)
    | some result =>
      obtain ⟨ctr,node⟩ := result
      rw [ev] at ret
      have unode := post.node ctr node (equiv ▸ ev)
      rw [if_neg (show ¬u.getReg .x10 ≠ u.getReg .x0 by rw [ret]; exact not_not_intro rfl)] at branch
      obtain ⟨b, sb, pcb, bx, b6, bm⟩ := B.nextL _ (show (u.setPC _).pc = _ from rfl)
      have back := B.layerBack b pcb
      have bix : b.getReg .x8 = W (i+1) := by
        change b.getReg .x8 = u.getReg .x8 + 1 at bx
        rw [bx, ui]; exact (BitVec.ofNat_add (n := 64) i 1).symm
      have dest : (if b.getReg .x8 ≠ b.getReg .x6 then B.entry + 212 else B.entry + 236) =
          (if n = 0 then B.entry + 236 else B.entry + 212) := by
        rw [bix, b6]; by_cases hn : n = 0
        · have e : i+1 = 4 := by omega
          simp [hn, e, W]
        · have ne : W (i+1) ≠ 4 := by
            intro eq; have e := congrArg BitVec.toNat eq; rw [Dig.UTUPLE.toNat_W (by omega)] at e; change i+1 = 4 at e; omega
          rw [if_pos ne, if_neg hn]
      rw [dest] at back
      let endpc := if n = 0 then B.entry + 236 else B.entry + 212
      have mem (a' : Word) : (b.setPC endpc).getMem a' = u.getMem a' := bm.2 a'
      have rest := ih (i+1) (by omega) (b.setPC endpc) (((ku.pc _).same bm).pc endpc)
        (by rw [mem]; exact uid) rfl (by exact bix)
      have endnode : read128 (b.setPC endpc) 200 = node := by unfold read128; rw [mem, mem]; exact unode
      rw [endnode] at rest
      exact Finish.pre (Run.steps ((branch.trans sb).trans back)) rest

end ShrincsGolfCandidate.BigRung.M.Grouped.Layers
