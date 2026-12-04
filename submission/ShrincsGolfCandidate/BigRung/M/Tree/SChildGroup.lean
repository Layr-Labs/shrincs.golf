import ShrincsGolfCandidate.BigRung.M.Tree.SChildFgrp

namespace ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.M.Lib
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (CB GB FB Reaches RegsPreserved)

def tailProg (H : Hash) (p : Params) (g : ℕ) := trail (p.af 9 g) 0 (T129 (H (fgQ H p g))) 15 (p.gd g)

theorem group_spec (H : Hash) (p : Params) (g : ℕ) :
    qtrace H (p.group g) = qtrace H (batch (p.chain g) 3) ++ [fgQ H p g] ++ qtrace H (tailProg H p g) ∧
    (eval H (p.group g)).1 = (eval H (tailProg H p g)).1 ∧
    (eval H (p.group g)).2 = kept H p g 3 ++ (eval H (tailProg H p g)).2.toList := by
  have eq : p.group g = (do
      let cs ← batch (p.chain g) 3
      let a ← ask (packQuery (p.af 8 g) (cs.map Prod.fst))
      let r ← groupChain (p.af 9 g) (T129 a) 16 (p.gd g)
      pure (r.1,cs.filterMap Prod.snd ++ r.2.toList)) := rfl
  rw [eq]; simp only [qtrace_bind,qtrace_ask_bind,qtrace_pure,List.append_nil,eval_bind,eval_pure,eval_ask,eval_batch,
    group_trail,tailProg,fgQ,List.append_assoc,List.singleton_append]
  repeat' constructor

theorem group_len (H : Hash) (p : Params) (g : ℕ) : (eval H (p.group g)).2.length ≤ 4 := by
  rw [(group_spec H p g).2.2,List.length_append,tailProg,trail_len]; have := kept_le H p g 3; cases (p.gd g).isSome <;> simp <;> omega

def childRegs : List Reg := [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x24,.x25,.x26,.x27,.x28,.x29,.x30,.x31]
def groupRegs : List Reg := [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x24,.x25,.x26,.x28,.x29,.x30,.x31]
def extra (p : Params) (g : ℕ) := 63*(p.rev g).toNat + 20*(p.hid g).toNat

theorem groupOne {image : Image} (B : Blocks image) (H : Hash) (p : Params) (s : MachineState) (g : Fin 7)
    (i : ℕ) (hi : i+4 ≤ 28) (vs : List Value) (hlen : vs.length=g.val) (pk : Packed s 576 7 vs)
    (pc : s.pc = B.entry+36) (src : Source p s) (base : s.getReg .x24 = word (p.af 0 g)) (gn : s.getReg .x25=word g)
    (sel : s.getReg .x27 = word p.yes.toNat) (rs : s.getReg .x14=word (p.slotAt i)) (rb : s.getReg .x15=word (p.bitAt i)) :
    ∃ t, Reaches H image s t (1843+extra p g) (16291+extra p g) (qtrace H (p.group g)) ∧
      t.pc = B.entry+(if g.val+1=7 then 340 else 36) ∧ t.getReg .x25 = word (g.val+1) ∧
      t.getReg .x24 = word (p.af 0 (g.val+1)) ∧ t.getReg .x14 = word (p.slotAt (i+(eval H (p.group g)).2.length)) ∧
      t.getReg .x15 = word (p.bitAt (i+(eval H (p.group g)).2.length)) ∧ Packed t 576 7 (vs++[(eval H (p.group g)).1]) ∧
      t.getMem 576 = s.getMem 576 ∧ Source p t ∧ RegsPreserved s t groupRegs ∧ Effect GZone p i (eval H (p.group g)).2 s t := by
  have hg := g.isLt
  obtain ⟨a,init,ap,az,af,ak,asrc,ar,am⟩ := beginGroup B s p g pc gn sel src
  obtain ⟨b,runC,j⟩ := chains B H p a g i (by omega) asrc ap az ((ar _ (by decide)).trans gn)
    ((ar _ (by decide)).trans base) af ((ar _ (by decide)).trans rs) ((ar _ (by decide)).trans rb) ak 3 (by decide)
  have abr := ar.trans j.regs
  obtain ⟨f,comp,fp,flag,zero,buf,fsrc,fr,fm⟩ := compressGroup B H p b g j.pc ((abr _ (by decide)).trans base)
    ((abr _ (by decide)).trans gn) ((abr _ (by decide)).trans sel) j.src j.pack
  have join : B.gdist.entry+12 = B.gsplit.entry := by rw [B.gdist_pc,B.gsplit_pc,BitVec.add_assoc]; rfl
  let k := (kept H p g 3).length
  have hk : k ≤ 3 := kept_le ..
  have dig := fsrc.distances g (0:Fin 3)
  obtain ⟨u,lastRun,up,ubuf,us,ub,ur,um⟩ := core B.gdist B.gsplit join H p f (p.gd g) (B.gdist_pc ▸ fp) hg (by decide : 0<4)
    (((abr.trans fr) _ (by decide)).trans gn) (fun h => by contradiction) flag zero dig.2.2.2 buf
    (p.fits (by decide) (by omega)) (by decide) dig.2.1 (by decide) (by omega : i+k≤28)
    ((fr _ (by decide)).trans j.rs) ((fr _ (by decide)).trans j.rb)
  have sr := group_spec H p g
  have mm : Effect CZone p i (kept H p g 3) s f := by
    intro addr ha; rw [fm addr ha,j.mem addr ha,am,if_neg (by rintro rfl; exact ha (Or.inr (by decide)))]
  have tail : Effect CZone p (i+k) (eval H (tailProg H p g)).2.toList f u := fun addr ha => um addr (fun h => ha (Or.inl h))
  have whole : Effect CZone p i (eval H (p.group g)).2 s u := sr.2.2 ▸ mm.join tail
  have bounds : i+(eval H (p.group g)).2.length ≤ 28 := by have := group_len H p g; omega
  have safe : ∀ a : Word, 576 ≤ a.toNat → a.toNat < 704 → u.getMem a = s.getMem a := by
    intro a lo hi'; exact (whole a (by change ¬ ((128 ≤ _ ∧ _ < 192) ∨ (512 ≤ _ ∧ _ < 576)); omega)).trans
      (writes_below p a (by omega) _ _ bounds _)
  have prePK := pk.move (by omega) (by decide) (by decide) (t := u) (fun a l h => safe a (by omega) (by omega))
  have regs := (abr.trans fr).trans ur
  obtain ⟨z,store,zp,zn,zlimit,zbase,zr,zm⟩ := B.saveG u (by rw [up,B.gsplit_pc,BitVec.add_assoc]; rfl) g hg
    ((regs _ (by decide)).trans gn)
  have branch := B.backG z zp
  have test : z.getReg .x25 = z.getReg .x6 ↔ g.val+1=7 := by
    rw [zn,zlimit]; constructor
    · intro e; have := congrArg BitVec.toNat e; simpa only [wordval (by omega : g.val+1 < 2^64), show (7:Word).toNat=7 from rfl] using this
    · intro e; rw [e]; rfl
  rw [if_congr test rfl rfl] at branch
  let t := z.setPC (if g.val+1=7 then B.entry+340 else B.entry+36)
  have tm : ∀ a, t.getMem a = emit u 576 7 g a := fun a => zm a
  have outside : ∀ a : Word, ¬ (584 ≤ a.toNat ∧ a.toNat ≤ 696) → t.getMem a = u.getMem a := fun a ha =>
    (tm a).trans (emit_out hg (by decide) (by decide) ha)
  have eff : Effect GZone p i (eval H (p.group g)).2 s t := by
    intro addr ha; have noFB : ¬FB.contains addr := fun h => ha (Or.inr h)
    exact (outside addr (by change ¬ (576 ≤ _ ∧ _ < 704) at noFB; omega)).trans (whole addr (fun h => ha (Or.inl h)))
  have ebuf : cbWords u = buffer (p.af 9 g) 0 15 (eval H (p.group g)).1 := sr.2.1 ▸ ubuf
  have vals := cb_parts ebuf
  have count : i+(eval H (p.group g)).2.length = i+k+(p.gd g).isSome.toNat := by
    rw [sr.2.2,List.length_append,tailProg,trail_len]; omega
  have allRun := ((((((Reaches.of_steps init).trans runC).trans comp).trans lastRun).trans (Reaches.of_steps store)).trans (Reaches.of_steps branch))
  refine ⟨t,allRun.of_eq (by simp [extra,Params.hid]; omega) (by simp [extra,Params.hid]; omega)
      (by rw [sr.1]; simp [tailProg,List.append_assoc]),?_,zn,?_,count ▸ (zr _ (by decide)).trans us,count ▸ (zr _ (by decide)).trans ub,
    prePK.push (by decide) (by decide) (by omega) _ ⟨vals.1,vals.2.1,vals.2.2.1⟩ (hlen ▸ tm),
    (outside _ (by decide)).trans (safe _ (by decide) (by decide)),src.ofEffect bounds eff
      ⟨(outside _ (by decide)).trans vals.2.2.2.1,(outside _ (by decide)).trans vals.2.2.2.2⟩,
    widen (regs.trans zr) (by decide),eff⟩
  · change (if g.val+1=7 then _ else _) = _; by_cases eq : g.val+1=7 <;> simp [eq]
  · change z.getReg .x24 = _; rw [zbase,regs _ (by decide),base]; exact af_next ..

end ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

#print axioms ShrincsGolfCandidate.BigRung.M.Tree.SCHILD.groupOne
