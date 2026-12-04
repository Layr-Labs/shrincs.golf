import ShrincsGolfCandidate.BigRung.M.Tree.SChildCore

namespace ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.M.Lib
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (CB GB FB Reaches RegsPreserved)

def chainRegs : List Reg := [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x17,.x26,.x28,.x29,.x30,.x31]

theorem cbOutside {a : Word} (h : a.toNat < 128 ∨ 192 ≤ a.toNat) : ¬ CB.contains a := by
  change ¬ (128 ≤ _ ∧ _ < 192); omega

theorem chain_length (H : Hash) (p : Params) (g c : ℕ) :
    (eval H (p.chain g c)).2.toList.length = (p.rev g).toNat := by
  rw [chain_trail,eval_bind,trail_len,cd_flag]

theorem chainOne {image : Image} (B : Blocks image) (H : Hash) (p : Params) (s : MachineState)
    (g : Fin 7) (c : Fin 3) (i : ℕ) (hi : i < 28) (vs : List Value) (hlen : vs.length = c.val)
    (src : Source p s) (pc : s.pc = B.entry + 52) (cn : s.getReg .x26 = word c)
    (gn : s.getReg .x25 = word g) (base : s.getReg .x24 = word (p.af 0 g)) (flag : s.getReg .x16 = word (p.rev g).toNat)
    (rs : s.getReg .x14 = word (p.slotAt i)) (rb : s.getReg .x15 = word (p.bitAt i)) (pk : Packed s 512 3 vs) :
    ∃ t, Reaches H image s t (521+21*(p.rev g).toNat) (4649+21*(p.rev g).toNat) (qtrace H (p.chain g c)) ∧
      t.pc = B.entry + (if c.val+1=3 then 180 else 52) ∧ t.getReg .x26 = word (c.val+1) ∧
      t.getReg .x14 = word (p.slotAt (i+(p.rev g).toNat)) ∧ t.getReg .x15 = word (p.bitAt (i+(p.rev g).toNat)) ∧
      Packed t 512 3 (vs ++ [(eval H (p.chain g c)).1]) ∧ Source p t ∧ RegsPreserved s t chainRegs ∧
      Effect CZone p i (eval H (p.chain g c)).2.toList s t := by
  have hg := g.isLt; have hc := c.isLt
  obtain ⟨f, seedRun, fp, zero, fbuf, fr, fm⟩ := seedStart B H s pc cn hc src.sk
    (base ▸ p.tag (tag := 6) (by decide) (by omega)) (base ▸ p.tag (tag := 7) (by decide) (by omega))
    (p.fits (by decide) (by omega)) src.pad
  have fsrc := src.move (zero_pad fbuf) (fun a ha _ => fm a (cbOutside (by omega)))
  have digits := fsrc.distances g c
  have join : B.cdist.entry + 16 = B.csplit.entry := by rw [B.cdist_pc,B.csplit_pc,BitVec.add_assoc]; rfl
  obtain ⟨u,walkRun,up,ubuf,us,ub,ur,um⟩ := core B.cdist B.csplit join H p f (p.cd g c) (B.cdist_pc ▸ fp)
    hg (by omega : c.val < 4) ((fr _ (by decide)).trans gn) (fun _ => (fr _ (by decide)).trans cn)
    (by rw [cd_flag]; exact (fr _ (by decide)).trans flag) zero (by rw [cd_flag]; exact digits.2.2.1) fbuf
    (p.fits (by decide) (by omega)) (by omega) digits.1 (by decide) (by omega : i ≤ 28)
    ((fr _ (by decide)).trans rs) ((fr _ (by decide)).trans rb)
  rw [cd_flag] at walkRun us ub
  have cval : eval H (p.chain g c) = eval H (trail (p.af 7 g) c (eval H (chainStart (p.af 6 g) c p.sk)) 31 (p.cd g c)) := by rw [chain_trail,eval_bind]
  rw [← cval] at ubuf um
  have regs := fr.trans ur
  have bounds : i+(eval H (p.chain g c)).2.toList.length ≤ 28 := by rw [chain_length]; cases p.rev g <;> simp <;> omega
  have mem : Effect CB.contains p i (eval H (p.chain g c)).2.toList s u := fun a ha => (um a ha).trans (by rw [fm a ha])
  have pk' := pk.move (by omega) (by decide) (by decide) (t := u) (fun a lo hi' =>
    (mem a (cbOutside (by omega))).trans (writes_below p a (by omega) _ _ bounds _))
  have ret : u.pc = B.entry + 128 := by rw [up,B.csplit_pc,BitVec.add_assoc]; rfl
  obtain ⟨z,store,zp,zn,zlimit,zr,zm⟩ := B.saveC u ret c hc ((regs _ (by decide)).trans cn)
  have branch := B.backC z zp
  have test : z.getReg .x26 = z.getReg .x6 ↔ c.val+1=3 := by
    rw [zn,zlimit]; constructor
    · intro e; have := congrArg BitVec.toNat e; simpa only [wordval (by omega : c.val+1 < 2^64), show (3:Word).toNat=3 from rfl] using this
    · intro e; rw [e]; rfl
  rw [if_congr test rfl rfl] at branch
  let t := z.setPC (if c.val+1=3 then B.entry+180 else B.entry+52)
  have bm : ∀ a, t.getMem a = emit u 512 3 c a := fun a => zm a
  have outside : ∀ a : Word, ¬ GB.contains a → t.getMem a = u.getMem a := fun a ha =>
    (bm a).trans (emit_out hc (by decide) (by decide) (by change ¬ (512 ≤ _ ∧ _ < 576) at ha; omega))
  have effect : Effect CZone p i (eval H (p.chain g c)).2.toList s t := fun a ha =>
    (outside a (fun h => ha (Or.inr h))).trans (mem a (fun h => ha (Or.inl h)))
  have vals := cb_parts ubuf
  have rr := ((seedRun.trans walkRun).trans (Reaches.of_steps store)).trans (Reaches.of_steps branch)
  refine ⟨t, rr.of_eq (by simp; omega) (by simp; omega) (by simp [chain_trail]), ?_, zn,
    (zr _ (by decide)).trans us, (zr _ (by decide)).trans ub,
    pk'.push (by decide) (by decide) (by omega) _ ⟨vals.1,vals.2.1,vals.2.2.1⟩ (hlen ▸ bm),
    src.ofEffect bounds (fun a ha => effect a (fun h => ha (Or.inl h)))
      ⟨(outside _ (by decide)).trans vals.2.2.2.1,(outside _ (by decide)).trans vals.2.2.2.2⟩,
    widen (regs.trans zr) (by decide),effect⟩
  change (if c.val+1=3 then _ else _) = _; by_cases eq : c.val+1=3 <;> simp [eq]

end ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

#print axioms ShrincsGolfCandidate.BigRung.M.Tree.SCHILD.chainOne
