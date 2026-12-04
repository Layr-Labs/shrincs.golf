import ShrincsGolfCandidate.BigRung.M.Ver.StartTreeCall

namespace ShrincsGolfCandidate.BigRung.M.Ver.Start

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open Rv (Reaches read128)
open Spec (SigFlat Admissible digestIndex digestChild digestRank)

def mdigInput (v : Inputs) (flat : SigFlat) := Spec.digestInput (Spec.randomizer flat) v.msg (Spec.digestCounter flat)

theorem mdigTag (x : Word) : (x <<< 8) ||| 14 = x.setWidth 56 ++ 14#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, BitVec.getLsbD_setWidth]
  interval_cases j <;> simp (config := {decide := true})

theorem mdig_query {v : Inputs} {s t : MachineState} {flat : SigFlat} (h : Keep v s)
    (hu : Spec.unpack v.sig = some flat) (ctr : s.getReg .x10 = W (Spec.digestCounter flat)) (mem : MdigMem s t)
    (a0 : t.getReg .x10 = 256) (a1 : t.getReg .x11 = 64) : Lib.HN.query t = mdigInput v flat := by
  obtain ⟨randLo, randHi⟩ := Sig.words_of_read128 ((h.fields hu).rand)
  change s.getMem 2056 = _ at randHi
  have msg (i : ℕ) (hi : i < 4) : s.getMem (W (8*i)) = Lib.word256 v.msg i := by
    rw [h.mem _ (by left; change (8*i)%2^64 < 128; omega) (by unfold Lib.CntInit.InTab; change ¬ (_ ≤ (8*i)%2^64 ∧ _); simp only [Rv.DATA]; omega)]; exact Input.mem_msg _ _ _ i hi
  have mb : t.readWords 256 8 = [(s.getReg .x10 <<< 8) ||| 14, s.getMem 2048, s.getMem 2056,
      s.getMem 0, s.getMem 8, s.getMem 16, s.getMem 24, s.getMem 312] := by
    change [t.getMem 256,t.getMem 264,t.getMem 272,t.getMem 280,t.getMem 288,t.getMem 296,t.getMem 304,t.getMem 312] = _
    unfold MdigMem at mem
    rw [mem 256, mem 264, mem 272, mem 280, mem 288, mem 296, mem 304, mem 312]; rfl
  have bl : Lib.HN.blocks t = 0 := by unfold Lib.HN.blocks; rw [a1]; rfl
  rw [Lib.HN.query, bl, a0]; change queryOfWords 0 (t.readWords 256 8) = _
  have m0 := msg 0 (by decide); have m1 := msg 1 (by decide); have m2 := msg 2 (by decide); have m3 := msg 3 (by decide)
  change s.getMem 0 = _ at m0; change s.getMem 8 = _ at m1; change s.getMem 16 = _ at m2; change s.getMem 24 = _ at m3
  rw [mb, mdigTag, ctr, BitVec.setWidth_ofNat_of_le (by decide : 56 ≤ 64), randLo, randHi, m0, m1, m2, m3,
    h.zero 312 (by decide) (by decide) (by decide)]
  exact Lib.mdig_words _ _ _

theorem mdig_frame {s t : MachineState} (mem : MdigMem s t) (x : Word) (hx : Live x) : t.getMem x = s.getMem x := by
  have miss : x.toNat < 256 ∨ 312 ≤ x.toNat := by
    rcases hx with hx|rfl|rfl <;> first | decide | unfold Static at hx; omega
  rw [mem]; split_ifs <;> first | rfl | subst x; exfalso; revert miss; decide

theorem parsed_of_admit {s t : MachineState} {d : BitVec 256} (p : Dig.ADMIT.Post s t)
    (hash : Dig.ADMIT.digest s = d) (hd : Admissible d) : Parsed d t := by
  have ok := (Dig.ADMIT.admissible_iff d).mp hd
  have reach : Dig.ADMIT.reached (Dig.ADMIT.digest s) = 4 := by
    rw [hash, Dig.ADMIT.reached, if_pos (show Dig.ADMIT.GateOk d from ok.1), ok.2]; rfl
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · rw [p.idx, hash, Dig.UTUPLE.toNat_W (by have := (digestIndex d).isLt; omega)]
  · rw [p.ct i (by rw [reach]; exact i.isLt), hash, Dig.UTUPLE.toNat_W (by have := childBound d i; omega)]
  · rw [p.rho i (by rw [reach]; exact i.isLt), hash, Dig.UTUPLE.toNat_W (by have := hd.2 i; change _ < 118119665664 at this; omega)]

variable {im : Riscv.Image} (B : Blocks im) (H : Hash) {v : Inputs}

theorem digest_run (flat : SigFlat) (hu : Spec.unpack v.sig = some flat) (s : MachineState)
    (pc : s.pc = B.entry + 20) (hs : Keep v s) (base : s.getReg .x9 = 5328) : ∃ t,
      Run H im s t 403 [mdigInput v flat] ∧ t.pc = B.entry + 120 ∧ Keep v t ∧
      t.getReg .x10 = (if Admissible (H (mdigInput v flat)) then 0 else 1) ∧
      (Admissible (H (mdigInput v flat)) → Parsed (H (mdigInput v flat)) t) := by
  obtain ⟨a, sa, pa, ax, ay, az, al, am⟩ := B.counter s pc
  have ka := hs.same am
  rw [base] at ax
  have pos : Lib.GETBITS.pos a = 0 := by unfold Lib.GETBITS.pos; rw [ay]; rfl
  have width : Lib.GETBITS.width a = 25 := by unfold Lib.GETBITS.width; rw [az]; rfl
  have pre : Lib.GETBITS.Pre a := ⟨by rw [width]; decide, by rw [ax]; decide, by rw [ax, pos]; decide,
    by rw [al]; exact B.even 36 (by decide)⟩
  obtain ⟨g, rg, pg, gp⟩ := Lib.GETBITS.contract B.getbits H a pa pre
  have kg := ka.same (show Same a g from ⟨gp.regs _ (by decide), gp.mem⟩)
  have gb : Lib.GETBITS.base a = 5328 := by rw [gp.addr, pos, ax]; rfl
  have ctr : g.getReg .x10 = W (Spec.digestCounter flat) := by
    rw [gp.value, gb, pos, width]; exact congrArg W ((ka.fields hu).digestGETBITS)
  obtain ⟨b, sb, pb, bx, byLen, bl, bsp, bm⟩ := B.mdig g (pg.trans al)
  have kb := kg.frame bsp (mdig_frame bm)
  have eq := mdig_query kg hu ctr bm bx byLen
  have pr : Lib.HN.Pre b := ⟨by rw [byLen]; decide, by rw [byLen]; decide, by rw [bx]; decide, by rw [bx,byLen]; decide,
    by rw [bl]; exact B.even 116 (by decide)⟩
  obtain ⟨u, ru, pu, up⟩ := Lib.HN.contract B.hn H b pb pr
  have count : Lib.HN.blocks b = 0 := by unfold Lib.HN.blocks; rw [byLen]; rfl
  have rh : Run H im b u 133 [mdigInput v flat] := by
    change Reaches H im b u 4 (3 + 130*(Lib.HN.blocks b+1)) [Lib.HN.query b] at ru
    rw [eq, count] at ru; exact ⟨_,_,ru,by decide,by decide⟩
  have ku := kb.hn up
  obtain ⟨e, se, pe, elink, em⟩ := B.gate u (pu.trans bl)
  have ke := ku.same em
  have dig : Dig.ADMIT.digest e = H (mdigInput v flat) := by
    rw [← eq]; apply Dig.ADMIT.digest_of_words
    all_goals rw [em.2]; first | exact up.w0 | exact up.w1 | exact up.w2 | exact up.w3
  obtain ⟨t, rt, pt, tp⟩ := Dig.ADMIT.contract B.admitB H e pe
    ⟨ke.sp, ke.loaded, by rw [elink]; exact B.even 120 (by decide)⟩
  have bound : Dig.ADMIT.steps (Dig.ADMIT.digest e) ≤ 230 := by unfold Dig.ADMIT.steps; split_ifs <;> omega
  have endRun : Run H im e t 230 [] := ⟨_,_,rt,bound,bound⟩
  have startRun : Run H im s g 19 [] := (Run.steps sa).cat ⟨_,_,rg,le_rfl,le_rfl⟩
  refine ⟨t, ((((startRun.cat (.steps sb)).cat rh).cat (.steps se)).cat endRun), pt.trans elink, ?_, ?_, parsed_of_admit tp dig⟩
  · apply ke.frame (tp.regs _ (by decide)); intro x hx; apply tp.frame
    change ¬(1280 ≤ x.toNat ∧ x.toNat < 1352)
    rcases hx with hx|rfl|rfl <;> first | decide | unfold Static at hx; omega
  · rw [tp.a0, dig]

end ShrincsGolfCandidate.BigRung.M.Ver.Start

#print axioms ShrincsGolfCandidate.BigRung.M.Ver.Start.digest_run
