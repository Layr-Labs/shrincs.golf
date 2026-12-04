import ShrincsGolfCandidate.BigRung.M.Grouped.VLayerRetry
namespace ShrincsGolfCandidate.BigRung.M.Grouped.VLayerRetry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open Rv (Reaches RegsPreserved read128)
open Image (verifyImage)
open Ver.VLAYER
open Spec (LAYERS layer frozen)

abbrev rootProg (s : MachineState) (i : Fin LAYERS) (ds : List Nat) :=
  GroupedSpec.layerRoot (frozen.layer i) i (qOf s i) ds (valsOf s i,pathOf s i)

private theorem root_run (H : Hash) (i : Fin LAYERS) (s t₀ : MachineState) (w0 : Word)
    (xs : Nat → Nat) (hw0 : w0.toNat = Spec.wordAH 2 i 0 (qOf s i))
    (hval : ∀ c < (layer i).chains, valAt t₀ ((le i).slot + 16 * c) ((le i).extraBit + c) =
      valAt s ((le i).slot + 16 * c) ((le i).extraBit + c)) :
    let ends := (List.range (layer i).chains).map fun j => Spec.eval H (walkJ i w0 xs t₀ j)
    let b := H (Spec.packQuery (Spec.wordAH 3 i 0 (qOf s i)) ends)
    Spec.qtrace H (rootProg s i ((List.range (layer i).chains).map xs)) =
        (((List.range (layer i).chains).flatMap fun j => Spec.qtrace H (walkJ i w0 xs t₀ j)) ++
          Spec.packQuery (Spec.wordAH 3 i 0 (qOf s i)) ends ::
            Spec.qtrace H (Spec.climb (Spec.onodeWord i) (qOf s i) (pathOf s i) 0 (Spec.T128 b) (layer i).height)) ∧
      Spec.eval H (rootProg s i ((List.range (layer i).chains).map xs)) = Spec.eval H
        (Spec.climb (Spec.onodeWord i) (qOf s i) (pathOf s i) 0 (Spec.T128 b) (layer i).height) := by
  intro ends b
  have hwalk : ∀ c ∈ List.range (frozen.layer i).l,
      Spec.walk (Spec.wordAH 2 i 0 (qOf s i)) c ((frozen.layer i).radix c - 1 -
          (((List.range (layer i).chains).map xs).getD c 0))
        ((valsOf s i).getD c 0) (((List.range (layer i).chains).map xs).getD c 0) = walkJ i w0 xs t₀ c := by
    intro c hc
    rw [List.mem_range, frozen_l] at hc
    rw [getD_map_range _ _ _ _ hc, valsOf, getD_map_range _ _ _ _ hc, frozen_radix i c hc, walkJ, hw0, hval c hc]
  have hmap : (List.range (frozen.layer i).l).mapM (fun c =>
      Spec.walk (Spec.wordAH 2 i 0 (qOf s i)) c ((frozen.layer i).radix c - 1 -
          (((List.range (layer i).chains).map xs).getD c 0))
        ((valsOf s i).getD c 0) (((List.range (layer i).chains).map xs).getD c 0)) =
      (List.range (layer i).chains).mapM (walkJ i w0 xs t₀) := by
    rw [mapM_congr' _ hwalk, frozen_l]
  unfold rootProg GroupedSpec.layerRoot
  simp only [hmap, frozen_h, Spec.qtrace_bind, Spec.eval_bind, Spec.qtrace_ask, Spec.eval_ask, Spec.qtrace_mapM,
    Spec.eval_mapM, List.cons_append, List.nil_append]
  exact ⟨by rw [List.flatMap_def], rfl⟩

structure Accepted (i : Fin LAYERS) (s t : MachineState) (v : BitVec 128) : Prop where
  pc : t.pc=s.getReg .x1
  res : t.getReg .x10=0
  node : read128 t 0xc8=v
  frame : ∀ a, ¬ Writes a → t.getMem a=s.getMem a
  z176 : t.getMem 176=0
  z184 : t.getMem 184=0
  regs : RegsPreserved s t clobbers

theorem accepted {H : Hash} {i : Fin LAYERS} {s t : MachineState} (hs : Pre i s) {c : Nat}
    (ready : AtTest blocks H i s t c) {ds : List Nat} (hit : acceptor i (H (query s i c))=some ds) :
    ∃ v k cy, Reaches H verifyImage t v k cy (Spec.qtrace H (rootProg s i ds)) ∧
      k≤8000 ∧ cy≤64000 ∧ Accepted i s v (Spec.eval H (rootProg s i ds)) := by
  obtain ⟨hh, hl', hw, ho, hl1, hl24, hh10, hw2, hw37, ho30, ho10, hs1, hs2, hs16, heb, hcb1, hcb2, hop1,
    hop2, hop3, hop4⟩ := consts i
  have hi4 : (i:Nat)<4 := i.isLt
  have hqlt : qOf s i < 2^39 := lt_of_le_of_lt (Nat.div_le_self _ _) hs.idx
  have hlo : (t.getMem 0xc8).toNat = Spec.lowWord (H (query s i c)) := by rw [ready.w0]; rfl
  have hhi : (t.getMem 0xd0).toNat = Spec.highWord (H (query s i c)) := by rw [ready.w1]; rfl
  have ok : Spec.AcceptWords (layer i) (Spec.lowWord (H (query s i c))) (Spec.highWord (H (query s i c))) := by
    by_contra fail
    have hn := decode_none i _ fail
    rw [show acceptor i (H (query s i c))=none from hn] at hit
    contradiction
  have ds_eq := Option.some.inj (hit.symm.trans (decode_some i _ ok))
  subst ds
  have raw : Spec.AcceptWords (layer i) (t.getMem 0xc8).toNat (t.getMem 0xd0).toNat := by rwa [hlo,hhi]
  have br := VLayerBlocks.accepted t ready.pc (by rw [ready.res,if_pos raw])
  obtain ⟨t₀,u,ru,hpcu,hIu,hhigh,h832,hfr₀,_,_,hreg₀,h18₀⟩ :=
    to_loop_end blocks H i s t hs ready br raw
  obtain ⟨v,k,cy,rv,hk,hc,pcv,code,node,fr,regs,z1,z2⟩ :=
    from_loop_end blocks H i s t t₀ u _ _ hs ready hpcu hIu h832 hfr₀ hreg₀ h18₀
  have hw0 : (BinOp.eval .or (s4 i (qOf s i)) 2).toNat = Spec.wordAH 2 i 0 (qOf s i) :=
    ah_word i (qOf s i) 2 hi4 hqlt (by norm_num)
  have hval : ∀ c < (layer i).chains, valAt t₀ ((le i).slot + 16 * c) ((le i).extraBit + c) =
      valAt s ((le i).slot + 16 * c) ((le i).extraBit + c) := fun c hc =>
    valAt_congr _ _ _ _ (by omega) (by omega) (by omega) (fun a ha => hhigh a (by omega))
  obtain ⟨hq,he⟩ := root_run H i s t₀ _ _ hw0 hval
  rw [hlo,hhi] at ru node rv
  have hsum := ok.2.2
  refine ⟨v,_,_,(ru.trans rv).of_eq rfl rfl ?_,?_,?_,pcv,code,?_,fr,z1,z2,regs⟩
  · rw [hq,List.range_eq_range']
  · rw [loopSteps_eq,hsum]; have := digitSum_le i; omega
  · rw [loopCycles_eq,hsum]; have := digitSum_le i; omega
  · exact node.trans he.symm
end ShrincsGolfCandidate.BigRung.M.Grouped.VLayerRetry
