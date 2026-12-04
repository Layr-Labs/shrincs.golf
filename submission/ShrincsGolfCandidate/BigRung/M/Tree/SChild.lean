import ShrincsGolfCandidate.BigRung.M.Tree.SChildGroups

namespace ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.M.Lib
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches Routine RegsPreserved FB NB read128)

structure Pre (p : Params) (s : MachineState) : Prop where
  src : Source p s
  idx : s.getMem 1280 = word p.idx
  gc : s.getReg .x10 = word p.gc
  sel : s.getReg .x11 = word p.yes.toNat
  rs : s.getReg .x14 = word p.slot
  rb : s.getReg .x15 = word p.bit
  link : (s.getReg .x4).toNat % 2 = 0

def steps (p : Params) := if p.yes then 13144 else 12918
def cycles (p : Params) := if p.yes then 114539 else 114313

structure Post (H : Hash) (p : Params) (s t : MachineState) : Prop where
  key : read128 t 200 = (eval H p.child).1
  count : (eval H p.child).2.length = if p.yes then 11 else 0
  mem : Effect Zone p 0 (eval H p.child).2 s t
  pad : t.getMem 176=0 ∧ t.getMem 184=0
  regs : RegsPreserved s t childRegs

theorem count_values (H : Hash) (p : Params) : (eval H p.child).2.length = if p.yes then 11 else 0 := by
  have bal := fee_balance H p 7 (by decide); rw [final_fees H,← (child_parts H p).2.2] at bal
  cases hy : p.yes <;> simp [hy] at bal ⊢ <;> omega

set_option maxHeartbeats 850000 in
theorem contract {image : Image} (B : Blocks image) (H : Hash) (p : Params) :
    Routine H image B.entry .x4 (Pre p) (fun _ => steps p) (fun _ => cycles p)
      (fun _ => qtrace H p.child) (Post H p) := by
  intro s pc hp
  obtain ⟨f,init,fp,fs,fb,fg,fr,fm⟩ := B.init s pc
  have tag : tagBase s = word (p.af 0 0) := by rw [tagBase,hp.idx,hp.gc]; exact af_init p.gc.isLt p.idx.isLt
  have frame : ∀ a, ¬ FB.contains a → f.getMem a = s.getMem a := by
    intro a ha; rw [fm,if_neg (by rintro rfl; exact ha (by decide)),if_neg (by rintro rfl; exact ha (by decide))]
  have src := hp.src.move ⟨(frame _ (by decide)).trans hp.src.pad.1,(frame _ (by decide)).trans hp.src.pad.2⟩
    (fun a ha _ => frame a (by change ¬ (576 ≤ _ ∧ _ < 704); omega))
  have pk : Packed f 576 7 [] := Packed.empty (by rw [fm]; rfl)
  obtain ⟨u,run,j⟩ := groups B H p f src fp (fs.trans hp.sel) (fb.trans tag) fg
    ((fr _ (by decide)).trans hp.rs) ((fr _ (by decide)).trans hp.rb) pk 7 (by decide)
  have regs := fr.trans j.regs
  obtain ⟨t,fin,tp,_,key,tm,tr⟩ := finish B.toExitBlocks H u j.pc (by rw [regs _ (by decide)]; exact hp.link)
  have header : u.getMem (word 576) = word (p.af 10 0) := by
    change u.getMem 576 = _; rw [j.header,fm]; change tagBase s ||| 10 = _; rw [tag]; exact p.tag (by decide) (by decide)
  have len : (keys H p 7).length = 7 := (List.length_map ..).trans (results_len ..)
  have q0 := packedQuery_eq (s := u) (base := 576) (cap := 7) (blocks := 1) (w := p.af 10 0) (vs := keys H p 7) j.pack len (p.fits (by decide) (by decide)) header (by decide)
  have q : fpkInput u = pkQ H p := q0
  have parts := child_parts H p
  have rr := ((Reaches.of_steps init).trans run).trans fin
  refine ⟨t,rr.of_eq (by rw [final_fees H p]; cases hy:p.yes <;> simp [steps,hy])
    (by rw [final_fees H p]; cases hy:p.yes <;> simp [cycles,hy]) (by simpa only [q,List.nil_append] using parts.1.symm),
    tp.trans (regs _ (by decide)),?_,count_values H p,?_,
    ⟨(tm _ (by decide)).trans j.src.pad.1,(tm _ (by decide)).trans j.src.pad.2⟩,widen (regs.trans tr) (by decide)⟩
  · rw [key,q,parts.2.1]; rfl
  · intro a ha; rw [parts.2.2,tm a (fun h => ha (Or.inr h)), j.mem a (fun h => ha (Or.inl h)),
      frame a (fun h => ha (Or.inl (Or.inr h)))]

end ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

#print axioms ShrincsGolfCandidate.BigRung.M.Tree.SCHILD.contract
