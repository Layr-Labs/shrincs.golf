import ShrincsGolfCandidate.BigRung.M.Tree.STreeRed
import ShrincsGolfCandidate.BigRung.M.Tree.STreeAligned

namespace ShrincsGolfCandidate.BigRung.M.Tree.STREE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches Routine RegsPreserved read128 tailBit)
open OTSKEY (nl nw slot0 bit0 entryAddr xd nb)
open REDUCE (WN lvAddr)

theorem contract {image : Image} (B : Blocks image) (H : Hash) (i : Fin LAYERS) (ch : Choice) (hRecord : machineSel ch < size i → OTSKEY.HasRecorder B.ots) :
    Routine H image B.entry .x3 (Pre i ch) (fun _ => steps i ch) (fun _ => cycles i ch)
      (fun s => qtrace H (prog i s ch)) (Post H i ch) := by
  intro s pc p
  obtain ⟨t, rt, pt, inv⟩ := runLeaves B H i s ch hRecord p pc
  obtain ⟨v, st, pv, v4, args, pre, vl, rg, mm⟩ := redCall B H i s ch p t pt inv
  obtain ⟨u, ru, pu, post⟩ := REDUCE.contract B.red H (words i s) v pv pre
  rw [v4] at pu
  have ret := Rv.Steps.ret (B.ret u pu)
  have regs := REDUCE.reg_chain (REDUCE.reg_chain inv.regs rg) (OTSKEY.regs_mono post.regs (by decide : ∀ r ∈ REDUCE.clob, r ∈ clob))
  have mem (x : Word) (h : ¬ ((Rv.NB.sub 0 40).contains x ∨ lvPrefix (size i) x ∨
      (ch.isSome = true ∧ pathStart i ≤ x.toNat ∧ x.toNat < pathStart i+16*ht i))) : u.getMem x = t.getMem x :=
    (post.frame x (fun bad => h ((args.writes x).mp bad))).trans (mm x)
  have lower := (bounds i).2.2.1; have upper := (bounds i).2.2.2.1
  have samesig : SigEq i t u := by
    apply sigEqOf; intro x h; apply mem x
    change ¬ ((192 ≤ x.toNat ∧ x.toNat < 232) ∨ (8192 ≤ x.toNat ∧ _) ∨ (_ ∧ _ ∧ _))
    dsimp only [sigPart] at h; unfold pathStart at *; omega
  have parts := prog_parts H i s ch
  have eqTrace : REDUCE.prog (words i s) v = climbAll (words i s) 0 (ht i) (leaves H i s ch) := by
    rw [REDUCE.prog,args.height,vl]
  simp only [eqTrace,REDUCE.steps,REDUCE.cycles,args.height,args.pp] at ru
  have root := post.root; rw [vl, args.height] at root
  have selected (someCh : ch.isSome = true) : specSel ch = machineSel ch ∧ machineSel ch < size i ∧ pathPtr i ch = WN (pathStart i) := by
    cases ch with
    | none => contradiction
    | some pair => obtain ⟨n,ds⟩ := pair; exact ⟨rfl,(p.record n ds rfl).1,rfl⟩
  have cbframe (x : Word) (hx : x.toNat < 192) : u.getMem x = t.getMem x := by
    apply mem x; change ¬ ((192 ≤ x.toNat ∧ _) ∨ (8192 ≤ x.toNat ∧ _) ∨ (_ ∧ pathStart i ≤ x.toNat ∧ _))
    unfold pathStart; omega
  have full := (((rt.trans (Reaches.of_steps st)).trans ru).trans (Reaches.of_steps ret))
  refine ⟨_, full.of_eq ?_ ?_ ?_, ?_,
    ?_, ?_, ?_, ?_, (cbframe 176 (by decide)).trans inv.cb48, (cbframe 184 (by decide)).trans inv.cb56, regs⟩
  · rfl
  · rfl
  · simpa only [List.append_nil] using parts.1.symm
  · change u.getReg .x3 &&& ~~~1#64 = _; rw [regs .x3 (by decide), Rv.and_not_one_of_even p.link]
  · rw [parts.2]; exact root
  · intro someCh
    obtain ⟨same,lt,_⟩ := selected someCh
    rw [parts.2]; dsimp only [Prod.snd, Prod.fst]; rw [same, REDUCE.rangeAt _ _ lt]
    exact (inv.recorded lt).move ⟨samesig.slots, samesig.bits⟩
  · intro someCh e he
    obtain ⟨same,_,ptr⟩ := selected someCh
    have nz : v.getReg .x13 ≠ 0 := by rw [args.path, ptr]; exact pathNe i
    have cap := post.path nz e (args.height ▸ he)
    rw [args.path, ptr, REDUCE.wadd, args.sel, vl] at cap
    rw [parts.2]; dsimp only [Prod.snd]; rw [REDUCE.rangeAt _ _ he, same]; exact cap
  · intro x free
    by_cases pad : 176 ≤ x.toNat ∧ x.toNat < 192
    · by_cases aligned : x.toNat % 8 = 0
      · have casesx : x = 176 ∨ x = 184 := by
          rcases (show x.toNat = 176 ∨ x.toNat = 184 by omega) with eq | eq
          · exact Or.inl (BitVec.eq_of_toNat_eq eq)
          · exact Or.inr (BitVec.eq_of_toNat_eq eq)
        rcases casesx with rfl | rfl
        · exact (cbframe 176 (by decide)).trans (inv.cb48.trans p.cb48.symm)
        · exact (cbframe 184 (by decide)).trans (inv.cb56.trans p.cb56.symm)
      · exact unaligned_frame full x aligned
    change u.getMem x = s.getMem x
    apply (mem x ?_).trans (inv.frame x (fun bad => free (Or.inl ⟨bad,pad⟩)))
    rintro (nbx | lvx | pathx)
    · exact free (Or.inr (Or.inl nbx))
    · exact free (Or.inl ⟨Or.inr (Or.inl lvx),pad⟩)
    · exact free (Or.inr (Or.inr pathx))

#print axioms contract

end ShrincsGolfCandidate.BigRung.M.Tree.STREE
