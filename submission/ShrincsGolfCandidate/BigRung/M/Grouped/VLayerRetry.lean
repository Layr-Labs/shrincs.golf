import ShrincsGolfCandidate.BigRung.M.Grouped.VLayerBlocks
import ShrincsGolfCandidate.BigRung.M.Grouped.VLayerSpec
import ShrincsGolfCandidate.BigRung.M.Ver.Blocks.VLAYER
import ShrincsGolfCandidate.BigRung.M.Ver.VLAYER
namespace ShrincsGolfCandidate.BigRung.M.Grouped.VLayerRetry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open Rv (Reaches RegsPreserved NB DB XD read128)
open Image (verifyImage)
open Ver.VLAYER
open Spec (LAYERS)
abbrev blocks := Ver.Blocks.Verify.vlayer
abbrev query (s : MachineState) (i : Fin LAYERS) := Spec.layerInput i (qOf s i) (read128 s 0xc8)
abbrev acceptor (i : Fin LAYERS) := Spec.decodeDigits (Spec.frozen.layer i)

private theorem miss_reg {H : Hash} {i : Fin LAYERS} {s t : MachineState} {c : Nat}
    (ready : AtTest blocks H i s t c) (miss : acceptor i (H (query s i c)) = none) :
    t.getReg .x10 = 1 := by
  rw [ready.res,if_neg]
  intro h
  rw [ready.w0,ready.w1] at h
  have ok := decode_some i (H (query s i c)) h
  rw [show Spec.decodeDigits (Spec.frozen.layer i) (H (query s i c)) = none from miss] at ok
  contradiction

structure Exit (i : Fin LAYERS) (s t : MachineState) : Prop where
  pc : t.pc = s.getReg .x1
  res : t.getReg .x10 = 1
  frame : ∀ a, ¬ Writes a → t.getMem a = s.getMem a
  z176 : t.getMem 176 = 0
  z184 : t.getMem 184 = 0
  regs : RegsPreserved s t clobbers

theorem exhaust {H : Hash} {i : Fin LAYERS} {s t : MachineState} (hs : Pre i s) {c : Nat}
    (ready : AtTest blocks H i s t c) (bound:c<2^62) (last:(c+1)%106=0)
    (miss : acceptor i (H (query s i c)) = none) :
    ∃ u, Reaches H verifyImage t u 11 14 [] ∧ Exit i s u := by
  have code := miss_reg ready miss
  have mask : rv64_remu (t.getMem 328+1) 106=0 := by rw [ready.held.ctr,VLayerBlocks.low_mask c bound,last]; rfl
  obtain ⟨u,ru,pu,ur,um⟩ := VLayerBlocks.exhausted t ready.pc (by rw [code]; decide) mask
  have rr := Rv.Steps.ret (blocks.ret u pu)
  have ra : u.getReg .x1=s.getReg .x1 := (ur _ (by decide)).trans (ready.regs _ (by decide))
  refine ⟨_,Reaches.of_steps (ru.trans rr),?_,?_,?_,?_,?_,?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _
    rw [ra]; exact Rv.and_not_one_of_even hs.link
  · exact (ur _ (by decide)).trans code
  · intro a ha; exact (um a).trans (ready.frame a ha)
  · exact (um 176).trans ((ready.nb 176 (by decide) (by decide) (by decide)).trans hs.zCB.1)
  · exact (um 184).trans ((ready.nb 184 (by decide) (by decide) (by decide)).trans hs.zCB.2)
  · intro r hr; change u.getReg r=_
    apply (ur r ?_).trans (ready.regs r ?_)
    all_goals cases r <;> first | exact absurd (by decide) hr | decide

theorem one_more {H : Hash} {i : Fin LAYERS} {s t : MachineState} (hs : Pre i s) {c : Nat}
    (ready : AtTest blocks H i s t c) (bound:c<2^62) (next:(c+1)%106≠0)
    (miss : acceptor i (H (query s i c)) = none) :
    ∃ u k cy, Reaches H verifyImage t u k cy [query s i (c+1)] ∧ k ≤ 204 ∧ cy ≤ 480 ∧
      AtTest blocks H i s u (c+1) := by
  have code := miss_reg ready miss
  have mask : rv64_remu (t.getMem 328+1) 106≠0 := by
    rw [ready.held.ctr,VLayerBlocks.low_mask c bound]
    intro e
    have v := congrArg BitVec.toNat e
    change ((c+1)%106)%2^64=0 at v; omega
  obtain ⟨u,ru,pu,addr,len,link,ur,um⟩ := VLayerBlocks.again t ready.pc (by rw [code]; decide) mask
  have hb : Lib.HN.blocks u=0 := by simp [Lib.HN.blocks,len]
  have keep (a : Word) (ha:a≠328) : u.getMem a=t.getMem a := by rw [um,if_neg ha]
  have w : TrialWords i s u (c+1) := by
    refine ⟨(keep 320 (by decide)).trans ready.held.header,?_,(keep 336 (by decide)).trans ready.held.lo,
      (keep 344 (by decide)).trans ready.held.hi⟩
    rw [um,if_pos rfl,ready.held.ctr]; exact (BitVec.ofNat_add (n:=64) c 1).symm
  have q : Lib.HN.query u=query s i (c+1) := by
    rw [Lib.HN.query,hb,addr]
    change queryOfWords 0 [u.getMem 320,u.getMem 328,u.getMem 336,u.getMem 344,
      u.getMem 352,u.getMem 360,u.getMem 368,u.getMem 376] = _
    rw [w.header,w.ctr,w.lo,w.hi, keep 352 (by decide),keep 360 (by decide),
      keep 368 (by decide),keep 376 (by decide),ready.nb 352 (by decide) (by decide) (by decide),
      ready.nb 360 (by decide) (by decide) (by decide),ready.nb 368 (by decide) (by decide) (by decide),
      ready.nb 376 (by decide) (by decide) (by decide),hs.zDB.1,hs.zDB.2.1,hs.zDB.2.2.1,hs.zDB.2.2.2]
    exact odig_eq i _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hs.idx) _ _
  obtain ⟨v,rv,pv,vp⟩ := Lib.HN.contract blocks.hn H u pu
    ⟨by rw [len]; decide,by rw [len]; decide,by rw [addr]; decide,by rw [addr,len]; decide,by rw [link]; decide⟩
  obtain ⟨x,k,cy,rx,bk,bc,hx⟩ := decode_hash_state blocks H i s v hs (c+1) (pv.trans link)
    ((vp.regs _ (by decide)).trans ((ur _ (by decide)).trans ready.x18))
    ((vp.regs _ (by decide)).trans ((ur _ (by decide)).trans ready.x19))
    ((vp.regs _ (by decide)).trans ((ur _ (by decide)).trans ready.x20))
    (by rw [vp.w0,q]) (by rw [vp.w1,q])
    ⟨(vp.frame 320 (by decide)).trans w.header,(vp.frame 328 (by decide)).trans w.ctr,
      (vp.frame 336 (by decide)).trans w.lo,(vp.frame 344 (by decide)).trans w.hi⟩
    (fun r hr => (vp.regs r (fun hm => hr (by simp at hm ⊢; tauto))).trans
      ((ur r (fun hm => hr (by simp at hm ⊢; tauto))).trans (ready.regs r hr)))
    (fun a hn hd hx => (vp.frame a hn).trans ((keep a (fun e => by subst a; exact hd (by decide))).trans (ready.nb a hn hd hx)))
  change Reaches H verifyImage u v 4 (3+130*(Lib.HN.blocks u+1)) [Lib.HN.query u] at rv
  rw [hb,q] at rv
  exact ⟨_,_,_,((Reaches.of_steps ru).trans (rv.trans rx)).of_eq rfl rfl (by simp),by omega,by omega,hx⟩
end ShrincsGolfCandidate.BigRung.M.Grouped.VLayerRetry
