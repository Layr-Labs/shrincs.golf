-- Modified 2026-12-19 (Yukon, R-w1: the twins pick moves into the twins free words at 0x2680; idea: Yukon K5, hole: unit W): `freeCode` words 23..42 (0x2680) hold the twins' `Guard.pickCode` and `j 0x6984`.
-- Modified 2026-12-19 (Yukon, R-f2: the decoder tail and the books generator's end check move into the twins free words at 0x2624 (plan: unit K5; hole: unit W)): `freeCode` words 0..22: the decoder's finish block and ranks head, then `Lz.bEnd`.
-- Modified 2026-12-19 (Yukon, R-t1: shared twins check): `Twins.code` = the selector's two exit dispatchers ++ `freeCode` (43 free words at 0x2624); the twins lemmas run the selector's words (`Sel`); `At` carries s10 = 1 and sp < 0xfa0000; the searches take `sel`.
-- Modified 2026-12-19 (Yukon, R-s2: the signer's rank words 9..20 move into the top copy's spare words at 0x31dc; idea: Yukon K5, layout survey: unit W): the top copy's last 12 program words hold the signer's rank words 9..20 (`ranksTailWords`, `At.ranksTail`).
-- Modified 2026-12-19 (Yukon, R-s: the top search's program copy jumps to the shared one; the paths head moves into its words; idea: Yukon K5): the top copy at 0x318c jumps to `Setup.program` (`topBody`, `top_entry_s`); `callCode` dispatches on sp and ends in `callRest` at 0x3190 (`call_test`, `call_run`, `call_top`); the paths head sits at 0x319c (`At.pathHead`); the lower call takes 15 steps.
-- Modified 2026-12-18 (Yukon, R-p1: the grid put shares the walk's copy via an sp dispatcher)
-- R-p1: the walk is `walkBody` with `hop` (`j 0x627c`) at 0x3474; the searches take the dispatcher (`disp` at 0x627c) for `loop_back_disp`; `Job.Valid.grid`.
-- Modified 2026-12-18 (Yukon, R-e: one walk copy, chains block in the lower search's old walk words; idea: RKursatV, submission 9f8877ef): the walk's exit slots jump to D0/D8 (`exhausted` = `Retry.slotCode`); `top_route` routes the top search through them.
-- Modified 2026-12-18 (Yukon, R-a: one CODE_sort, the calls go to the selector's copy at 0x3560; idea: iwantaname21, submission b2b61243): the search loop calls the selector's `CODE_sort` at 0x3560; `Installed`/`SearchAt`/`Lower.At` take the sort address `sp` (layouts: `fallbackSort offerPre`, runs: 0x3560).
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Adjust address loads to the shared data layout. Update intermediate signer byte-size identities. Relocate absolute addresses for shared width-43 tables. Reassemble both halves of the relocated address. Use the shortened NTT section size. Adjust the address materialized with LUI and ADDI. Reserve 42 words for the shared digit decoder before the unrank entry.
import ShrincsGolfCandidate.Match.Machine.KeygenTopOk
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.UFts
import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolfCandidate.Match.Machine.FoldUnified


namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Scheme Survive.Link Packed
open ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000

/-- Variant of `Retry.Linked` omitting `chains` and `mid`, which `DpBoot.program` patches in Layout E'. -/
structure Linked' (im : Image) : Prop where
  offers : PartnersAt im
  entry : CodeAt im restPC [0x1440106f#32]
  d0 : CodeAt im d0PC d0Code
  d8 : CodeAt im d8PC d8Code
  start : CodeAt im (restPC+584) [0xba1ff1ef#32]
  stop : CodeAt im stopPC [0x00000513#32]
  hit : CodeAt im pickPC hitCode
  again : CodeAt im (u1P 44) [0xdb418067#32]
  won : CodeAt im (startPC+4) [0x00018067#32]
  lost : CodeAt im (startPC+8) [0xff418067#32]
  jumps : ∀ s : MachineState,
    (s.pc = hitPC → Steps im s 1 1 (s.setPC (startPC+4))) ∧
    (s.pc = failPC → Steps im s 1 1 (s.setPC (startPC+8)))

def Linked.toLinked' {im : Image} (h : Linked im) : Linked' im :=
  ⟨h.offers, h.entry, h.d0, h.d8, h.start, h.stop, h.hit, h.again, h.won, h.lost, h.jumps⟩

variable {im : Image} {s : MachineState}

theorem enter' (hc : Linked' im) (pc : s.pc = restPC+584) :
    Steps im s 1 1 ((s.setReg .x3 pickPC).setPC rootPC) := by
  have hf : fetch im s = some (.base (.JAL .x3 0x1ffba0)) :=
    (CodeAt.fetch_at hc.start 0 _ rfl s (by simpa using pc)).trans rfl
  have hs : ordinaryStep s (.base (.JAL .x3 0x1ffba0)) =
      some ((s.setReg .x3 pickPC).setPC rootPC) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pc]
    rfl
  exact Steps.step hf hs (Steps.refl _)

theorem resume_run' (hc : Linked' im) (pc : s.pc = u1P 44) (link : s.getReg .x3 = pickPC) :
    Steps im s 1 1 (s.setPC restPC) :=
  return3 hc.again 0xdb4 rfl pc (by rw [link]; rfl)

theorem miss_exit' (hc : Linked' im) (pc : s.pc = failPC) :
    Steps im s 2 2 (s.setPC ((s.getReg .x3 + signExtend12 0xff4) &&& ~~~1#64)) :=
  ((hc.jumps s).2 pc).trans (return3 hc.lost 0xff4 rfl rfl rfl)

theorem win_exit' (hc : Linked' im) (pc : s.pc = hitPC) :
    Steps im s 2 2 (s.setPC ((s.getReg .x3 + signExtend12 0) &&& ~~~1#64)) :=
  ((hc.jumps s).1 pc).trans (return3 hc.won 0 rfl rfl rfl)

theorem exhausted' (hc : Linked' im) (pc : s.pc = restPC+576) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = outPC ∧ t.getReg .x10 = 0 ∧
      RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_,symRun_sound zeroBlock hc.stop s pc trivial,rfl,rfl,
    SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩

theorem walk_entry' (hc : Linked' im) (pc : s.pc = restPC) : Steps im s 1 1 (s.setPC sharedPC) :=
  jump hc.entry 4420#21 rfl pc

theorem d0_test' (hc : Linked' im) (pc : s.pc = d0PC) :
    ∃ t, Steps im s 2 2 t ∧
      t.pc = (if (s.getReg .x2).ult 0xfa0000#64 then restPC+576 else d0PC+8) ∧
      RegsPreserved [.x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im d0PC (d0Code.take 2) := by simpa using CodeAt.sub hc.d0 0 2 (by decide)
  refine ⟨_,symRun_sound d0Test c s pc trivial,?_,SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _⟩
  rw [Result.toState,SymState.toState_pc]
  change (if (s.getReg .x2).ult 0xfa0000#64 then 9012#64 else 8816#64) = _
  by_cases h : (s.getReg .x2).ult 0xfa0000#64 = true
  · rw [if_pos h,if_pos h]; rfl
  · rw [if_neg h,if_neg h]; rfl

theorem d8_test' (hc : Linked' im) (pc : s.pc = d8PC) :
    ∃ t, Steps im s 2 2 t ∧
      t.pc = (if (s.getReg .x2).ult 0xfa0000#64 then restPC+584 else d8PC+8) ∧
      RegsPreserved [.x3] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im d8PC (d8Code.take 2) := by simpa using CodeAt.sub hc.d8 0 2 (by decide)
  refine ⟨_,symRun_sound d8Test c s pc trivial,?_,SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _⟩
  rw [Result.toState,SymState.toState_pc]
  change (if (s.getReg .x2).ult 0xfa0000#64 then 9020#64 else 8836#64) = _
  by_cases h : (s.getReg .x2).ult 0xfa0000#64 = true
  · rw [if_pos h,if_pos h]; rfl
  · rw [if_neg h,if_neg h]; rfl

theorem miss_lower' (hc : Linked' im) (sh : Shared im) (pc : s.pc = sharedPC+576)
    (ult : (s.getReg .x2).ult 0xfa0000#64 = true) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = restPC+576 ∧ RegsPreserved [.x25] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t,run,pt,g,m⟩ := d0_test' hc (s := s.setPC d0PC) rfl
  rw [if_pos (by rw [MachineState.getReg_setPC]; exact ult)] at pt
  exact ⟨t,(slot0 sh pc).trans run,pt,fun r hr => (g r hr).trans MachineState.getReg_setPC,
    fun a => (m a).trans MachineState.getMem_setPC⟩

theorem accept_lower' (hc : Linked' im) (sh : Shared im) (pc : s.pc = sharedPC+584)
    (ult : (s.getReg .x2).ult 0xfa0000#64 = true) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = restPC+584 ∧ RegsPreserved [.x3] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t,run,pt,g,m⟩ := d8_test' hc (s := s.setPC d8PC) rfl
  rw [if_pos (by rw [MachineState.getReg_setPC]; exact ult)] at pt
  exact ⟨t,(slot8 sh pc).trans run,pt,fun r hr => (g r hr).trans MachineState.getReg_setPC,
    fun a => (m a).trans MachineState.getMem_setPC⟩

theorem miss_top' (hc : Linked' im) (sh : Shared im) (pc : s.pc = sharedPC+576)
    (sp : s.getReg .x2 = 0xfa0000#64) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = 0x3488 ∧ t.getReg .x24 = 0 ∧ t.getReg .x25 = 0 ∧
      RegsPreserved [.x24,.x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u,run,pu,g,m⟩ := d0_test' hc (s := s.setPC d0PC) rfl
  rw [if_neg (by rw [MachineState.getReg_setPC,sp]; decide)] at pu
  have c : CodeAt im (d0PC+8) (d0Code.drop 2) := CodeAt.sub hc.d0 2 3 (by decide)
  refine ⟨_,((slot0 sh pc).trans run).trans (symRun_sound d0Top c u pu trivial),rfl,rfl,rfl,?_,?_⟩
  · have gt : RegsPreserved [.x24,.x25] u (d0Top.res.toState u) := SymState.regsPreserved rfl u _
    exact fun r hr => (gt r hr).trans ((g r (fun h => hr (by simp_all))).trans MachineState.getReg_setPC)
  · exact fun a => ((SymState.memEq_of_nil rfl u _) a).trans ((m a).trans MachineState.getMem_setPC)

theorem accept_top' (hc : Linked' im) (sh : Shared im) (pc : s.pc = sharedPC+584)
    (sp : s.getReg .x2 = 0xfa0000#64) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = 0x3488 ∧ RegsPreserved [.x3] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u,run,pu,g,m⟩ := d8_test' hc (s := s.setPC d8PC) rfl
  rw [if_neg (by rw [MachineState.getReg_setPC,sp]; decide)] at pu
  have c : CodeAt im (d8PC+8) (d8Code.drop 2) := CodeAt.sub hc.d8 2 1 (by decide)
  refine ⟨_,((slot8 sh pc).trans run).trans (symRun_sound d8Top c u pu trivial),rfl,?_,?_⟩
  · have gt : RegsPreserved [] u (d8Top.res.toState u) := SymState.regsPreserved rfl u _
    exact fun r hr => (gt r (by simp)).trans ((g r hr).trans MachineState.getReg_setPC)
  · exact fun a => ((SymState.memEq_of_nil rfl u _) a).trans ((m a).trans MachineState.getMem_setPC)

theorem fail_run' (hc : Linked' im) (pc : s.pc = failPC) (link : s.getReg .x3 = pickPC) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = outPC ∧ t.getReg .x10 = 0 ∧
      RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have a := miss_exit' hc pc
  rw [link] at a
  obtain ⟨t,c,p,z,g,m⟩ := exhausted' hc (s := s.setPC stopPC) rfl
  exact ⟨_,a.trans c,p,z,g,m⟩

private theorem index_eq' {p b : Word} {B y : Nat} (base : b + 24#64 = BitVec.ofNat 64 B)
    (ptr : p = BitVec.ofNat 64 (B+24*y)) (hy : y < 65536) :
    (p-b) / 24#64 + 18446744073709551615#64 = BitVec.ofNat 64 y := by
  have h : p-b = BitVec.ofNat 64 (24*(y+1)) := by
    rw [ptr,BitVec.ofNat_add,← base,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add]
    rw [BitVec.add_assoc,BitVec.add_comm (24#64),BitVec.add_comm b,BitVec.add_sub_cancel]
  have div : (p-b) / 24#64 = BitVec.ofNat 64 (y+1) := by
    apply BitVec.eq_of_toNat_eq
    rw [h,BitVec.toNat_udiv,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega : y+1 < 2^64)]
    exact Nat.mul_div_cancel_left _ (by decide : 0 < 24)
  rw [div,ofN_dec]

theorem hit_run' (hc : Linked' im) (pc : s.pc = hitPC) (link : s.getReg .x3 = pickPC) {B st e y : Nat}
    (base : s.getReg .x25 + 24#64 = BitVec.ofNat 64 B)
    (ptr : s.getReg .x21 = BitVec.ofNat 64 (B+24*y)) (hy : y < 65536)
    (ubase : s.getReg .x27 = BitVec.ofNat 64 UB)
    (fixed : ub s 128 = BitVec.ofNat 64 e) (dest : ub s 136 = BitVec.ofNat 64 (ptU st)) :
    ∃ t n, n ≤ 15 ∧ Steps im s n (n+3) t ∧ t.pc = twinPC ∧
      t.getReg .x24 = BitVec.ofNat 64 ((prU st e y).1+1) ∧
      t.getReg .x25 = BitVec.ofNat 64 ((prU st e y).2+1) ∧
      RegsPreserved hitClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have pre : Steps im s 2 2 (s.setPC pickPC) := by
    have run := win_exit' hc pc
    rw [link] at run
    exact run
  have c := CodeAt.sub hc.hit 0 8 (by decide)
  rw [List.drop_zero] at c
  have ubase' : (s.setPC pickPC).getReg .x27 = BitVec.ofNat 64 UB := ubase
  have run : Steps im s 10 13 (indices.res.toState (s.setPC pickPC)) :=
    pre.trans (symRun_sound indices c (s.setPC pickPC) rfl (by
      simp only [Result.obligs,indices.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ubase']
      decide))
  let u := indices.res.toState (s.setPC pickPC)
  have ys : u.getReg .x5 = BitVec.ofNat 64 y := index_eq' base ptr hy
  have es : u.getReg .x6 = BitVec.ofNat 64 e := by
    change s.getMem (s.getReg .x27+128#64) = _
    rw [ubase]; exact fixed
  have side : u.pc = if st%2 = 1 then pickPC+44 else pickPC+32 := by
    simp only [u,Result.toState_pc,indices.res,E.eval,CmpOp.eval,beq_iff_eq]
    change (if s.getMem (s.getReg .x27+136#64) = s.getReg .x27+32#64 then _ else _) = _
    rw [ubase]
    change (if ub s 136 = _ then _ else _) = _
    rw [dest]
    unfold ptU
    split <;> decide
  have g : RegsPreserved hitClob s u := SymState.regsPreserved rfl (s.setPC pickPC) _
  have mem : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl (s.setPC pickPC) _
  have endCode : CodeAt im (pickPC+44) (hitCode.drop 11) := CodeAt.sub hc.hit 11 2 (by decide)
  change Steps im s 10 13 u at run
  generalize u = v at ys es side g mem run
  by_cases odd : st%2 = 1
  · rw [if_pos odd] at side
    have finish := symRun_sound oneBased endCode v side trivial
    refine ⟨_,12,by decide,run.trans finish,rfl,?_,?_,g.trans
      (SymState.regsPreserved (clob := hitClob) rfl v _) (by decide) (by decide),fun a => mem a⟩
    · change v.getReg .x6 + 1#64 = _
      rw [es,prU,if_pos odd,BitVec.ofNat_add]
    · change v.getReg .x5 + 1#64 = _
      rw [ys,prU,if_pos odd,BitVec.ofNat_add]
  · rw [if_neg odd] at side
    have swap := symRun_sound exchange (CodeAt.sub hc.hit 8 3 (by decide)) v side trivial
    have finish := symRun_sound oneBased endCode _ (show (exchange.res.toState v).pc = pickPC+44 from rfl) trivial
    have g' : RegsPreserved hitClob v (exchange.res.toState v) := SymState.regsPreserved rfl v _
    refine ⟨_,15,le_rfl,(run.trans swap).trans finish,rfl,?_,?_,(g.trans (c := hitClob) g' (by decide) (by decide)).trans
      (SymState.regsPreserved (clob := hitClob) rfl _ _) (by decide) (by decide),fun a => mem a⟩
    · change v.getReg .x5 + 1#64 = _
      rw [ys,prU,if_neg odd,BitVec.ofNat_add]
    · change v.getReg .x6 + 1#64 = _
      rw [es,prU,if_neg odd,BitVec.ofNat_add]

theorem finish' (hc : Linked' im) {U : Up} {F B n j κ m : Nat} {h : HalfP}
    {t : MachineState} {r : ResultP} (post : RootPost U F B n j h ((s.setReg .x3 pickPC).setPC rootPC) t r κ m)
    (bounds : ∀ p ∈ h.q, p.1 < h.l.es.length ∧ p.2 < h.r.es.length)
    (left : h.l.es.length < 65536) (right : h.r.es.length < 65536) :
    ∃ v a b, Steps im t a b v ∧ a ≤ b ∧ b ≤ 18 ∧ After U F n j h s v r (1+κ+b) m := by
  obtain ⟨regs,mem,le,H⟩ := post
  have link : t.getReg .x3 = pickPC := regs .x3 (by decide)
  have old : RegsPreserved changed s t := by
    intro r hr
    refine (regs r ?_).trans ?_
    · exact fun h => hr (by simp [changed,h])
    · cases r <;> first | rfl | exact False.elim (hr (by decide))
  rcases r with (_|⟨p,z⟩)|⟨n',j'⟩
  · obtain ⟨v,run,pc,r10,gr,mr⟩ := fail_run' hc H.1 link
    exact ⟨_,_,_,run,le_rfl,by decide,old.trans gr (by decide) (by decide),
      fun a ha => (mr a).trans (mem a ha),le,pc,r10,by have := H.2; omega⟩
  · obtain ⟨pc,bill,hp,base,ubase,dest,⟨e,y,eq,fixed,ptr⟩,ds,dec,ok,digs⟩ := H
    have hy : y < 65536 := by
      have valid := bounds p hp
      rw [eq,prU] at valid
      split at valid <;> simp only at valid <;> omega
    obtain ⟨v,a,ha,run,pv,vl,vr,gr,mr⟩ := hit_run' hc pc link base ptr hy ubase fixed dest
    exact ⟨_,_,_,run,by omega,by omega,old.trans gr (by decide) (by decide),
      fun a ha => (mr a).trans (mem a ha),le,pv,by omega,hp,by rw [eq]; exact vl,
      by rw [eq]; exact vr,ds,dec,ok,fun i hi => (mr _).trans (digs i hi)⟩
  · obtain ⟨pc,v8,v9,v23,vq,vn,vj,n1,n2,n3,j2,bill⟩ := H
    exact ⟨_,_,_,resume_run' hc pc link,le_rfl,by decide,old,mem,le,
      rfl,v8,v9,v23,vq,vn,vj,n1,n2,n3,j2,by omega⟩

set_option maxRecDepth 8000 in
theorem queue_run' (hc : Linked' im) {d : Plan} {U : Up} {F n j k : Nat} {h : HalfP} {c : Ctx}
    (a : Popped d U F n j h s) (up : UpOK U) (fa : F%8 = 0) (fl : MS_TAB_END+48 ≤ F)
    (fh : F+144 ≤ Survive.RO_FOLD_ODD)
    (ask : ∀ v w, c.ask k 0 0 v w = wireHWots U.y U.tree U.lf 0 v w)
    (nz : 1 ≤ n) (hn : n < 2 ^ 32) (hj : j < 2 ^ 32) :
    Amt im s (offP c (accU (skipOK U.y) U.y U.cr) k h.l h.r h.q n j)
      (62 + 58*h.q.length + 13800*(j+1)) (After U F n j h s) := by
  obtain ⟨u,p,q,cur,mem,pq,xl,xr⟩ := a.source
  have main := packed_offers hc.offers (s := (s.setReg .x3 pickPC).setPC rootPC) rfl cur mem pq a.bounds a.row xl xr
    a.left a.right
    ⟨a.sl.align,a.sl.low,a.sl.high,a.sl.short,a.sl.values⟩
    ⟨a.sr.align,a.sr.low,a.sr.high,a.sr.short,a.sr.values⟩
    up (a.fix.placed (fun _ _ => rfl)) a.sp fa fl fh a.offers a.budget ask nz hn hj
  rw [← bind_pure (offP ..)]
  refine (Amt.steps (Q := After U F n j h s) (k1 := 1)
    (K := 61 + 58*h.q.length + 13800*(j+1)) (enter' hc a.pc) le_rfl le_rfl
    (Amt.bind main (by clear * - j h; omega) ?_)).mono (by clear * - j h; omega) (fun _ _ _ _ _ h => h)
  intro t r κ m bound post
  obtain ⟨v,x,y,run,xy,le,hv⟩ := finish' (s := s) hc post a.bounds a.sl.short a.sr.short
  refine (Amt.steps (k1 := y) (K := 0) run xy le_rfl (Amt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ h => h)
  rw [Nat.add_zero,Nat.add_zero,← Nat.add_assoc]
  exact ⟨hv.1,hv.2.1,hv.2.2⟩

namespace Job
variable {J : Job} {t u : MachineState} {n j : Nat} {h : HalfP}

theorem dequeue' (hc : Linked' im) (sh : Shared im) (v : J.Valid) (a : J.State s n j) (live : J.Live s h)
    (hp : s.pc = sharedPC+160) (here : Here s 1) (head : (s.getReg .x6).toNat = headAt s 1)
    (ne : h.q ≠ []) :
    ∃ t z, z ≤ 41 ∧ Steps im s z z t ∧ Fixed J.d s t ∧
      J.Live t {h with q := h.q.tail} ∧ Popped J.d J.U J.F n j h t := by
  obtain ⟨l,r,st,qs⟩ := h
  cases qs with
  | nil => exact absurd rfl ne
  | cons p q =>
    have rows := v.rows a.desc
    obtain ⟨t0,z0,hz0,run0,pt0,xl0,xr0,reg0,mem0,cur0,_⟩ :=
      take_run sh.walk s hp v.plan a.desc rows live.tree live.even
        (live.refs.1 p List.mem_cons_self) v.loc.1 (by decide) here a.packet a.tree head
    rw [if_pos rfl] at pt0
    have below := v.below
    obtain ⟨t,run8,pt,g8,m8⟩ := accept_lower' hc sh pt0 (lower_ult ((reg0 _ (by decide)).trans a.sp) (by omega))
    have out0 : MemEqOutside (joinRange 1) s t0 := by
      intro b hb
      apply mem0
      simp only [joinRange,takeRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true] at hb ⊢
      omega
    have bounds := J.d.bounds
    have fixed0 := ask_fixed (d := J.d) (i := 1) (by omega) reg0 out0
    have f8 : Fixed J.d t0 t :=
      ⟨by unfold countAt; rw [m8],fun _ _ _ _ _ => m8 _,m8 _,fun _ _ => m8 _,
        fun r hr => g8 r ((by decide : ∀ r ∈ [Reg.x2,.x18,.x22,.x23], r ∉ [Reg.x3]) r hr)⟩
    have fixed := fixed0.trans f8
    have next0 := (live.tree.take v.plan rows live.even live.refs (fun _ => rfl) out0 cur0).2
    have b0 := a.walk fixed0
    have live1 : J.Live t0 ⟨l,r,st,q⟩ :=
      ⟨next0,live.even,⟨fun y hy => live.refs.1 y (List.mem_cons_of_mem _ hy),live.refs.2⟩⟩
    have live2 : J.Live t ⟨l,r,st,q⟩ := Filling.same live1 v.plan (v.rows b0.desc) m8
    have b := a.walk fixed
    obtain ⟨_,_,_,_,_,_,_,rl,rr⟩ := v.rows b.desc
    have mem : MemEqOutside (takeRange 1) s t := fun b hb => (m8 b).trans (mem0 b hb)
    have xl : t.getReg .x24 = BitVec.ofNat 64 (p.1+1) := (g8 _ (by decide)).trans xl0
    have xr : t.getReg .x25 = BitVec.ofNat 64 (p.2+1) := (g8 _ (by decide)).trans xr0
    refine ⟨t,z0+3,by omega,run0.trans run8,fixed,live2,pt,
      ⟨s,p,q,live.tree.2.2.1,mem,rfl,xl,xr⟩,live.refs.1,
      (g8 _ (by decide)).trans ((reg0 _ (by decide)).trans here.row),
      (b.desc.2 2 le_rfl (by omega)).2,(b.desc.2 3 (by decide) (by omega)).2,
      v.slab le_rfl (by omega) rl live2.tree.2.2.2.2.1 live.even.2.2.2.1,
      v.slab (by decide) (by omega) rr live2.tree.2.2.2.2.2 live.even.2.2.2.2,
      b.fix,b.sp,b.offers,b.skips⟩

theorem try_run' (hc : Linked' im) (sh : Shared im) (v : J.Valid) (f : Nat)
    (a : J.State s n j) (live : J.Live s h) (hp : s.pc = restPC) (here : Here s 1)
    (empty : h.q = []) (nz : 1 ≤ n) (hn : n < 2^32) (hj : j < 2^32)
    (fuel : J.l.cap + J.r.cap < f+h.s) :
    Amt im s (tryP J.ctx J.judge J.m J.l J.r J.k f n j h) (J.price f n j h)
      (J.Post s n h) := by
  induction f generalizing s n j h with
  | zero => have := live.budget; omega
  | succ f ih =>
    rw [tryP]
    unfold price
    have go := walk_entry' hc hp
    have fx0 : Fixed J.d s (s.setPC sharedPC) := Fixed.dispatch (fun _ => rfl) (fun _ _ => rfl)
    have a0 := a.walk fx0
    have live0 : J.Live (s.setPC sharedPC) h := Filling.same live v.plan (v.rows a.desc) (fun _ => rfl)
    have here0 : Here (s.setPC sharedPC) 1 := ⟨here.id,here.row,here.base⟩
    refine (Amt.steps (k1 := 1) go le_rfl le_rfl
      (Amt.bind (M := J.price (f+1) n j h - 1) (fill sh v a0 live0 rfl here0 empty)
        (by unfold price; omega) ?_)).mono (by unfold price; omega) (fun _ _ _ _ _ g => g)
    rintro u ⟨ok,b⟩ fee calls le ⟨⟨fix0,_,bLive,num,res⟩,adv⟩
    dsimp only at bLive num res adv ⊢
    have read : J.Live u b := bLive
    have fix := fx0.trans fix0
    have next := a.walk fix
    have remaining := read.budget.1
    have total : calls + used h = used b := by unfold used; omega
    have wr := wrWalk (J := J) fix
    cases ok with
    | false =>
      simp only [Bool.false_eq_true,if_false,restUP] at res ⊢
      obtain ⟨_,pu,_⟩ := res
      have below := v.below
      obtain ⟨w,go,pw,gw,mw⟩ := miss_lower' hc sh pu (lower_ult next.sp (by omega))
      obtain ⟨t,run,pt,fail,reg,mem⟩ := exhausted' hc pw
      refine (Amt.steps (k1 := 4) (K := 0) (go.trans run) le_rfl le_rfl (Amt.pure ?_)).mono
        (by unfold price space at *; omega) (fun _ _ _ _ _ g => g)
      exact ⟨fun p h => (mem p).trans ((mw p).trans (wr p h)),⟨(reg _ (by decide)).trans
        ((gw _ (by decide)).trans next.sp),Or.inl ⟨pt,fail,rfl⟩⟩,by omega⟩
    | true =>
      simp only [if_true] at res ⊢
      obtain ⟨bill,pu,ne,hu,head⟩ := res
      have step := adv ne
      have size := Live.length read
      obtain ⟨w,z,hz,pop,fx,tail,popped⟩ := dequeue' hc sh v next read pu hu head ne
      have sw := next.walk fx
      have ww := wr.trans (wrWalk (J := J) fx)
      have off := queue_run' (c := J.ctx) (k := J.k) hc popped v.up v.align v.low v.high
        (by intro l r; simp [ctx,upCtx]) nz hn hj
      refine (Amt.steps (k1 := z) (K := J.price (f+1) n j h - 1 - fee - z) pop le_rfl le_rfl ?_).mono
        (by unfold price; omega) (fun _ _ _ _ _ g => g)
      refine Amt.bind off (by unfold price; omega) ?_
      rintro t y cost m bound ⟨reg,mem,ml,result⟩
      have wt := ww.trans (wrQueue (J := J) mem)
      have sp := (reg .x2 (by decide)).trans sw.sp
      rcases y with (_|⟨p,ans⟩)|⟨n',j'⟩
      · exact Amt.pure ⟨wt,⟨sp,Or.inl ⟨result.1,result.2.1,rfl⟩⟩,by omega⟩
      · obtain ⟨pc,_,inQ,xl,xr,digs⟩ := result
        have ref := read.refs.1 p inQ
        obtain ⟨_,_,_,_,tl,tr⟩ := tail.tree.reframe v.plan (v.rows sw.desc)
          tail.even tail.refs (fun _ => rfl) (v.read mem)
        exact Amt.pure ⟨wt,⟨sp,Or.inr ⟨pc,(v.frame mem).descriptors sw.desc,b.l,b.r,
          p,ans,tl,tr,tail.even.2.2.2.1,tail.even.2.2.2.2,tail.refs.2.2.1,tail.refs.2.2.2,
          ref.1,ref.2,xl,xr,digs,rfl⟩⟩,by omega⟩
      · obtain ⟨pt,x8,x9,x23,zero,rn,rj,n1,n2,n3,j2,spent⟩ := result
        have restart := sw.again v reg mem x23 rn rj
        have refill : J.Live t {b with q := []} := Live.again (h := {b with q := b.q.tail}) tail v sw.desc mem zero
        have rec' := ih restart refill pt ⟨x8,x9,restart.table⟩ rfl n1 (by omega) (by omega)
          (by dsimp only; omega)
        refine rec'.mono ?_ ?_
        · simp only [price,used] at *
          omega
        · rintro out y cost' m' _ ⟨frame,exit,cap⟩
          exact ⟨wt.trans frame,exit,by simp only [used] at *; omega⟩

theorem full_run' (hc : Linked' im) (sh : Shared im) (v : J.Valid) (lower : J.d.layer.val < 3)
    (a : J.State s J.n SKIP_K) (pc : s.pc = restPC) (here : Here s 1)
    (initial : Packed.TreeAt J.d s (htShape J.d.layer) 1 (PSt.init (htShape J.d.layer))) :
    Amt im s (fullUP J.ctx J.judge (htShape J.d.layer) J.k) J.work fun t y _ calls =>
      MemEqOutside J.writes s t ∧ J.Exit t y ∧
      calls ≤ (htShape J.d.layer).lazyHard (fun _ => 1) J.k + mTop J.d.layer := by
  have cap := v.caps lower
  have live : J.Live s J.start := by
    rw [v.eq] at initial
    exact ⟨initial,Z.even_init (.join J.m J.n J.l J.r),indexed_init (.join J.m J.n J.l J.r)⟩
  have run := try_run' hc sh v (J.l.cap+J.r.cap+1) a live pc here rfl
    (by omega) cap.2.2.1 (by decide) (by simp [start])
  rw [v.entries,← cap.1,v.eq,fullUP]
  refine run.mono le_rfl ?_
  rintro t y cost m _ ⟨mem,exit,le⟩
  exact ⟨mem,exit,by omega⟩

end Job
end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Twins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.MemPreds
open Survive.Link Packed ShrincsGolfCandidate.S2769.Scheme

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

/-- Yukon R-t1: the lower search runs the selector's twins check at 0x3488 (entry `j 0x348c`);
the lower copy's old words hold the selector's two exit dispatchers (`dfailCode`, `d2Code`) and
43 free words at 0x2624 (`freeCode`, the old dead words); Yukon R-w1: words 23..42 (0x2680) hold the twins'
`Guard.pickCode` and `j 0x6984`. -/
def freeCode : List (BitVec 32) := [
  0x0117de93#32,0x1ffefe93#32,0x4dd2b023#32,0x0102be83#32,0x1ffefe93#32,
  0x4dd2b423#32,0x21c0206f#32,0x0ff00393#32,0x01a7d313#32,0x00001e37#32,
  0x491e0e13#32,0x03c35333#32,0x02737333#32,0x10683023#32,0x0a080813#32,
  0x0102b303#32,0x00003e37#32,0x1dce0067#32,0x00ff3837#32,0x5b080813#32,
  0x01028463#32,0x2380306f#32,0x3310206f#32,0x00a403b7#32,0x00a41e93#32,
  0x01d383b3#32,0x00531e93#32,0x01d383b3#32,0x00010eb7#32,0x01d50eb3#32,
  0x000e3603#32,0x008e3683#32,0x0003b283#32,0x0083bf03#32,0x0103bf83#32,
  0x0183b383#32,0x005eb023#32,0x01eeb423#32,0x01feb823#32,0x00c53023#32,
  0x00d53423#32,0x00753823#32,0x4750106f#32]

def code : List (BitVec 32) := Sr.TopE.Select.dfailCode ++ (Sr.TopE.Select.d2Code ++ freeCode)

shrincs_block binit := symRun { noAlias := true } ((Sr.TopE.Select.body.drop 1).take 6) 0x348c#64 6

structure Installed (im : Image) (sp : Word) : Prop where
  enter : CodeAt im twinPC [0x1180106f#32]
  body : CodeAt im 0x260c code
  sort : CodeAt im sp CODE_sort

/-- Yukon R-t1: the selector's words the lower search runs (its body, sort and the two exit words). -/
structure Sel (im : Image) : Prop where
  link : Sr.TopE.Select.Link im 0x3488
  ret : CodeAt im 0x3558 Sr.TopE.Select.retCode
  fail : CodeAt im 0x355c Sr.TopE.Select.failCode

section
variable (resume batch : List (BitVec 32)) (main fail : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte)

def signer := Left.marked resume batch main fail 0x1180106f (code ++ rest) extra

theorem size (space : resume.length+batch.length = 53) :
    (signer resume batch main fail rest extra).byteSize =
      132256 + 4*rest.length + extra.length := by
  rw [signer,Left.marked_size _ _ _ _ _ _ _ space,List.length_append,
    show code.length = 49 from rfl]; omega

theorem valid (space : resume.length+batch.length = 53)
    (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 132256 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (signer resume batch main fail rest extra).Valid ⟨2754⟩ layout69 := by
  apply Left.marked_valid _ _ _ _ _ _ _ space he ha
  rw [List.length_append,show code.length = 49 from rfl]; omega

theorem linked (space : resume.length+batch.length = 53) (hb : 939+rest.length < 2^32) :
    let im := signer resume batch main fail rest extra
    Installed im (fallbackSort offerPre) ∧ Left.Marked im ∧ Linked im ∧ Guard.Blocks im ∧ CodeAt im 0x2414 Guard.pickCode ∧
    CodeAt im startPC [main] ∧ CodeAt im outPC [fail] ∧ CodeAt im 0x26d0 rest := by
  have len : (code ++ rest).length = 49+rest.length := List.length_append
  obtain ⟨h,retry,guard,pick,enter,stop,win,c⟩ :=
    Left.marked_linked resume batch main fail 0x1180106f (code ++ rest) extra space (by omega)
  refine ⟨⟨win,?_,h.sorter⟩,h,retry,guard,pick,enter,stop,?_⟩
  · have a := CodeAt.sub c 0 49 (by omega)
    rw [List.drop_zero,← show code.length = 49 from rfl,List.take_left] at a
    exact a
  · have a := CodeAt.sub c 49 rest.length (by omega)
    rw [show (code ++ rest).drop 49 = rest from rfl,List.take_length] at a
    exact a
end

abbrev W := BitVec.ofNat 64
def cell (i : Nat) := 0x60000+32*i
def Index (s : MachineState) (i j : Nat) := s.getMem (W (cell i+24)) = W (j+1)

structure At (s : MachineState) (i : Nat) : Prop where
  id : s.getReg .x8 = W i
  table : s.getReg .x18 = 0x40000
  heap : s.getReg .x19 = 0x60000
  /-- Yukon R-t1: the selector's sort flag (s10) is set, and the lower search runs below 0xfa0000. -/
  flag : s.getReg .x26 = 1
  low : (s.getReg .x2).toNat < 0xfa0000

variable {im : Image} {s t u : MachineState} {i j eb n : Nat}

theorem At.sel (a : At s i) : Sr.TopE.Select.At s i := ⟨a.id,a.table,a.heap⟩

theorem At.of_sel (a : Sr.TopE.Select.At t i) (f : t.getReg .x26 = s.getReg .x26)
    (sp : t.getReg .x2 = s.getReg .x2) (b : At s j) : At t i :=
  ⟨a.id,a.table,a.heap,f.trans b.flag,by rw [sp]; exact b.low⟩

theorem visit (hs : Sel im) (pc : s.pc = 0x34a4) (a : At s i) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = 0x34b4 ∧ RegsPreserved [.x9,.x20] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x9 = W (stateAddr i) ∧
      t.getReg .x20 = W (cell i) := by
  obtain ⟨t,r,p,g,m,x,y⟩ := Sr.TopE.Select.visit hs.link (base := 0x3488) (by rw [pc]; rfl) a.sel
  exact ⟨t,r,p.trans rfl,g,m,x,y⟩

theorem load (hs : Sel im) (pc : s.pc = 0x34b4)
    (row : s.getReg .x9 = W (stateAddr i)) (hi : i < 2048)
    (addr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb) (flag : s.getReg .x26 = 1) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = 0x34bc ∧
      RegsPreserved [.x21] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x21 = W eb := by
  obtain ⟨t,r,p,g,m,x⟩ := Sr.TopE.Select.load hs.link (base := 0x3488) (by rw [pc]; rfl) row hi addr
  rw [flag,if_neg (show (1 : Word) ≠ 0 by decide)] at p
  exact ⟨t,r,p.trans rfl,g,m,x⟩

theorem call (hs : Sel im) (pc : s.pc = 0x34bc)
    (row : s.getReg .x9 = W (stateAddr i)) (hi : i < 2048)
    (cnt : countAt s (stateAddr i) = n) (addr : s.getReg .x21 = W eb) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = 0x3560 ∧
      RegsPreserved [.x1,.x10,.x11,.x13,.x17,.x25] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x1 &&& ~~~1#64 = 0x34d4 ∧
      t.getReg .x25 = W n ∧ t.getReg .x10 = 0xeda000 ∧ t.getReg .x11 = 0xef2000 ∧
      t.getReg .x13 = W eb ∧ t.getReg .x17 = 0 := by
  obtain ⟨t,r,p,g,m,ra,len,ta,tc,e,f⟩ :=
    Sr.TopE.Select.call hs.link (base := 0x3488) (by rw [pc]; rfl) row hi cnt addr
  exact ⟨t,r,p.trans rfl,g,m,ra.trans rfl,len,ta,tc,e,f⟩

/-- The selector's twins test; a twin leaves through the fail dispatcher to `stopPC`. -/
theorem test (hs : Sel im) (hc : Installed im 0x3560) (pc : s.pc = 0x34d4)
    (low : (s.getReg .x2).toNat < 0xfa0000) :
    ∃ t k, k ≤ 4 ∧ Steps im s k k t ∧ t.pc = (if s.getReg .x17 = 0 then 0x34d8 else stopPC) ∧
      RegsPreserved [.x6] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨u,r,p,g,m⟩ := Sr.TopE.Select.test hs.link (base := 0x3488) (by rw [pc]; rfl)
  by_cases h : s.getReg .x17 = 0
  · rw [if_pos h] at p
    exact ⟨u,1,by decide,r,by rw [if_pos h]; exact p.trans rfl,fun q _ => g q,m⟩
  · rw [if_neg h] at p
    have lu : (u.getReg .x2).toNat < 0xfa0000 := by rw [g]; exact low
    obtain ⟨t,rt,pt,gt,mt⟩ := Sr.TopE.Select.fail_lo hs.fail (CodeAt.sub hc.body 0 3 (by decide))
      (p.trans rfl) lu
    exact ⟨t,4,le_rfl,r.trans rt,by rw [if_neg h]; exact pt,
      fun q hq => (gt q hq).trans (g q),fun a => (mt a).trans (m a)⟩

theorem index (hs : Sel im) (pc : s.pc = 0x34d8) (hi : i < 2048)
    (p : s.getReg .x20 = W (cell i)) (b : s.getReg .x21 = W eb) (sel : Index s i j) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = 0x34f0 ∧ RegsPreserved [.x6,.x7] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x6 = W j ∧ t.getReg .x7 = W (eb+24*j) := by
  obtain ⟨t,r,q,g,m,x,y⟩ := Sr.TopE.Select.index hs.link (base := 0x3488) (by rw [pc]; rfl) hi p b sel
  exact ⟨t,r,q.trans rfl,g,m,x,y⟩

theorem value (hs : Sel im) (pc : s.pc = 0x34f0)
    (ptr : s.getReg .x7 = W (eb+24*j)) (al : eb%8 = 0) (bound : eb+24*(j+1) ≤ MEMORY_BYTES)
    {e : PEnt} (rec' : EntAt s eb j e) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = 0x3508 ∧ RegsPreserved [.x13,.x14,.x15,.x16] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x13 = nodeLo0 e.v ∧ t.getReg .x14 = nodeLo1 e.v ∧
      t.getReg .x15 = W e.li ∧ t.getReg .x16 = W e.ri := by
  obtain ⟨t,r,q,g,m,a,b,c,d⟩ :=
    Sr.TopE.Select.value hs.link (base := 0x3488) (by rw [pc]; rfl) ptr al bound rec'
  exact ⟨t,r,q.trans rfl,g,m,a,b,c,d⟩

def Written (s : MachineState) (i j : Nat) (v : Node) :=
  NodeAt s (W (cell i)) v ∧ s.getMem (W (cell i+24)) = W j

theorem write (hs : Sel im) (pc : s.pc = 0x3508) (hi : i < 2048)
    (p : s.getReg .x20 = W (cell i)) (ix : s.getReg .x6 = W j) {v : Node}
    (l : s.getReg .x13 = nodeLo0 v) (r : s.getReg .x14 = nodeLo1 v) (z : nodeHiBit v = 0) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = (if s.getReg .x16 = 0 then 0x3534 else 0x351c) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ MemEqOutside [(cell i,cell i+32)] s t ∧ Written t i j v := by
  obtain ⟨t,run,q,g,m,w⟩ := Sr.TopE.Select.write hs.link (base := 0x3488) (by rw [pc]; rfl) hi p ix l r z
  refine ⟨t,run,?_,g,m,w⟩
  rw [q]; split_ifs <;> rfl

theorem descend (hs : Sel im) (pc : s.pc = 0x351c) (a : At s i) (hi : i < 1024)
    {l r : Nat} (x : s.getReg .x15 = W (l+1)) (y : s.getReg .x16 = W (r+1)) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = 0x34a4 ∧ At t (2*i) ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside [(cell (2*i)+24,cell (2*i)+32),(cell (2*i+1)+24,cell (2*i+1)+32)] s t ∧
      Index t (2*i) l ∧ Index t (2*i+1) r := by
  obtain ⟨t,run,q,at',sp,f,m,il,ir⟩ :=
    Sr.TopE.Select.descend hs.link (base := 0x3488) (by rw [pc]; rfl) a.sel hi x y
  exact ⟨t,run,q.trans rfl,At.of_sel at' f sp a,sp,m,il,ir⟩

theorem back (hs : Sel im) (pc : s.pc = 0x3534) {b : Nat} (hb : b < 2)
    (lo : 1 ≤ i) (hi : i < 1024) (a : At s (2*i+b)) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = (if b = 0 then 0x34a4 else 0x3534) ∧
      At t (if b = 0 then 2*i+1 else i) ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨t,run,q,at',sp,f,m⟩ :=
    Sr.TopE.Select.back hs.link (base := 0x3488) (by rw [pc]; rfl) hb lo hi a.sel
  refine ⟨t,run,?_,At.of_sel at' f sp a,sp,m⟩
  rw [q]; split_ifs <;> rfl

variable {d : WalkPlan} {s t u v : MachineState} {i j k : Nat} {tr : Tr} {st : PSt}
theorem extend_range {rs ss : List (Nat × Nat)} (h : MemEqOutside rs s t)
    (inc : ∀ x ∈ rs, ∃ y ∈ ss, y.1 ≤ x.1 ∧ x.2 ≤ y.2) : MemEqOutside ss s t := by
  intro p out
  apply h
  intro x hx
  obtain ⟨y,hy,a,b⟩ := inc x hx
  have := out y hy
  omega


def ranges (d : WalkPlan) :=
  [(0x60040,cell (2*d.width)),(0x700000,d.limit),(0xeda000,0xf0a000)]

def Slot (s t : MachineState) (i : Nat) := Eqr s t (cell i) (cell i+32)
def Slab (d : WalkPlan) (s t : MachineState) (i : Nat) :=
  Eqr s t (d.entry i) (d.entry i+24*d.capacity i)

structure Frame (d : WalkPlan) (i : Nat) (s t : MachineState) : Prop where
  sp : t.getReg .x2 = s.getReg .x2
  mem : MemEqOutside (ranges d) s t
  heap : ∀ j, j < 2048 → ¬ Sub i j → Slot s t j
  slab : ∀ j, 2 ≤ j → j < 2*d.width → ¬ Sub i j → Slab d s t j

theorem Frame.same (sp : t.getReg .x2 = s.getReg .x2) (m : ∀ p, t.getMem p = s.getMem p) :
    Frame d i s t := ⟨sp,fun p _ => m p,fun _ _ _ _ _ _ => m _,fun _ _ _ _ _ _ _ => m _⟩

theorem Frame.trans (a : Frame d i s t) (b : Frame d i t u) : Frame d i s u :=
  ⟨b.sp.trans a.sp,a.mem.trans b.mem,
    fun j h g p l r => (b.heap j h g p l r).trans (a.heap j h g p l r),
    fun j l h g p x y => (b.slab j l h g p x y).trans (a.slab j l h g p x y)⟩

theorem Frame.up {e : Nat} (a : Frame d (2*i+e) s t) (he : e < 2) : Frame d i s t :=
  ⟨a.sp,a.mem,fun j h g => a.heap j h fun x => g (x.upZ he),
    fun j l h g => a.slab j l h fun x => g (x.upZ he)⟩

theorem Frame.rows (a : Frame d i s t) : Eqr s t 0x40000 0x60000 := by
  intro p lo hi
  apply a.mem
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp [ranges]; omega

def Other (d : WalkPlan) (i : Nat) (s t : MachineState) :=
  ∀ j, 2 ≤ j → j < 2*d.width → i ≠ j → Slab d s t j

theorem Frame.addRefs (a : Frame d i s t) (other : Other d i s t) (h : d.Valid) (il : 1 ≤ i) (ih : i < d.width)
    (sp : u.getReg .x2 = t.getReg .x2)
    (m : MemEqOutside [(cell (2*i)+24,cell (2*i)+32),(cell (2*i+1)+24,cell (2*i+1)+32)] t u) :
    Frame d i s u ∧ Other d i s u := by
  have bounds := d.bounds
  refine ⟨a.trans ?_,?_⟩

  refine ⟨sp,extend_range m ?_,?_,?_⟩
  · intro r hr
    refine ⟨(0x60040,cell (2*d.width)),by simp [ranges],?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl <;> unfold cell <;> dsimp <;> omega
  · intro j hj g p l r
    have nl : j ≠ 2*i := fun eq => g (eq.symm ▸ (Sub.reflZ (2*i)).upZ (e := 0) (by decide))
    have nr : j ≠ 2*i+1 := fun eq => g (eq.symm ▸ (Sub.reflZ (2*i+1)).upZ (e := 1) (by decide))
    apply m
    unfold cell at *
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp; omega
  all_goals
    intro j jl jh g p l r
    try refine Eq.trans ?_ (other j jl jh g p l r)
    have ml := (h.1 j jl jh).2.1
    have mh := WalkPlan.entry_room h jl jh
    have z := (WalkPlan.bucket_room h (i := 1) le_rfl (by omega)).2
    apply m
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [cell]; omega

theorem Frame.of_row (h : d.Valid) (il : 2 ≤ i) (ih : i < 2*d.width)
    (sp : t.getReg .x2 = s.getReg .x2)
    (m : MemEqOutside [(cell i,cell i+32),(d.entry i,d.entry i+24*d.capacity i),
      (0xeda000,0xf0a000)] s t) : Frame d i s t ∧ Other d i s t := by
  have bounds := d.bounds
  have low := (h.1 i il ih).2.1
  have high := WalkPlan.entry_room h il ih
  have z := (WalkPlan.bucket_room h (i := 1) le_rfl (by omega)).2
  refine ⟨⟨sp,extend_range m ?_,?_,?_⟩,?_⟩
  · simp only [ranges,List.forall_mem_cons,List.exists_mem_cons_iff,List.not_mem_nil,false_implies,
      implies_true,and_true,false_and,exists_false,or_false,cell]
    omega
  · intro j hj g p l r
    have ne : i ≠ j := by first | exact g | rintro rfl; exact g (Sub.reflZ _)
    apply m
    unfold cell at *
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp; omega
  all_goals
    intro j jl jh g p l r
    have a := (h.1 j jl jh).2.1
    have b := WalkPlan.entry_room h jl jh
    have ne : i ≠ j := by first | exact g | rintro rfl; exact g (Sub.reflZ _)
    apply m
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [cell]
    rcases lt_or_gt_of_ne ne with x|x
    · have := WalkPlan.slab_before h il x jh; omega
    · have := WalkPlan.slab_before h jl x ih; omega

structure Ready (d : WalkPlan) (orig s : MachineState) (i j : Nat) : Prop extends At s i where
  pc : s.pc = 0x34a4
  idx : Index s i j
  rows : Eqr orig s 0x40000 0x60000
  slab : ∀ k, 2 ≤ k → k < 2*d.width → Sub i k → Slab d orig s k

theorem Slot.index (a : Slot s t i) (h : Index s i j) : Index t i j :=
  (a _ (by omega) (by omega)).trans h

theorem Written.move {x : Node} (w : Written s i j x) (a : Slot s t i) : Written t i j x := by
  obtain ⟨⟨l,r,h⟩,ix⟩ := w
  simp only [Written,NodeAt,W,bv_ofNat_add (cell i) 8,bv_ofNat_add (cell i) 16] at *
  exact ⟨⟨(a _ le_rfl (by omega)).trans l,(a _ (by omega) (by omega)).trans r,
    (a _ (by omega) (by omega)).trans h⟩,(a _ (by omega) (by omega)).trans ix⟩

def Placed (s : MachineState) : VT → Nat → Prop
  | .low x n _, i => i < 2048 ∧ Written s i n x
  | .up x l r _, i => i < 2048 ∧ (∃ j, Written s i j x) ∧ Placed s l (2*i) ∧ Placed s r (2*i+1)

theorem Placed.move {x : VT} (a : Placed s x i)
    (m : ∀ j, j < 2048 → Sub i j → Slot s t j) : Placed t x i := by
  induction x generalizing i with
  | low => exact ⟨a.1,a.2.move (m i a.1 (Sub.reflZ _))⟩
  | up _ _ _ _ hl hr =>
    obtain ⟨b,⟨j,w⟩,l,r⟩ := a
    exact ⟨b,⟨j,w.move (m i b (Sub.reflZ _))⟩,
      hl l fun k h g => m k h (g.upZ (e := 0) (by decide)),
      hr r fun k h g => m k h (g.upZ (e := 1) (by decide))⟩

theorem Placed.output {x : VT} (a : Placed s x i) : VTAt s 0x60000 x i := by
  have base (i : Nat) : (0x60000 : Word) + BitVec.ofNat 64 (32*i) = W (cell i) := ad8 _ _
  induction x generalizing i with
  | low =>
    rw [VTAt,base,show (0x60000 : Word) + BitVec.ofNat 64 (32*i+24) = W (cell i+24) by
      unfold cell W; rw [Nat.add_assoc]; exact ad8 _ _]
    exact a.2
  | up _ _ _ _ hl hr =>
    rw [VTAt,base]
    exact ⟨a.2.1.choose_spec.1,hl a.2.2.1,hr a.2.2.2⟩

variable {d : WalkPlan} {orig s t u : MachineState} {i j : Nat} {im : Image}

def edits (d : WalkPlan) (i : Nat) :=
  [(cell i,cell i+32),(d.entry i,d.entry i+24*d.capacity i),(0xeda000,0xf0a000)]

def RowExit (s : MachineState) (i j : Nat) (e : PEnt) :=
  Written s i j e.v ∧ At s i ∧ s.getReg .x15 = W e.li ∧ s.getReg .x16 = W e.ri ∧
  s.pc = (if e.ri = 0 then 0x3534 else 0x351c)

theorem row (hs : Sel im) (hc : Installed im 0x3560) (h : d.Valid) (il : 2 ≤ i) (ih : i < 2*d.width)
    (room : d.capacity i ≤ 10260) (a : Ready d orig s i j) {tip : Bool} {es : List PEnt}
    (saved : Saved orig (d.entry i) tip es) (cap : es.length ≤ d.capacity i)
    (cnt : countAt orig (stateAddr i) = es.length)
    (ptr : (extractWord32 (orig.getMem (W (stateAddr i+8))) 0).toNat = d.entry i)
    (sel : j < es.length) :
    ∃ t k, k ≤ SFit.sortCost (d.capacity i)+29 ∧ Steps im s k k t ∧ (Frame d i s t ∧ Other d i s t) ∧
      (if (es.map PEnt.v).Nodup then RowExit t i j (record tip j (es.getD j default))
        else t.pc = stopPC) := by
  classical
  have b := d.bounds
  have low := (h.1 i il ih).2.1
  have high := WalkPlan.entry_room h il ih
  have z := (WalkPlan.bucket_room h (i := 1) le_rfl (by omega)).2
  obtain ⟨v,rv,pv,gv,mv,base,slot⟩ := visit hs a.pc a.toAt
  have read (off : Nat) (le : off ≤ 24) : v.getMem (W (stateAddr i+off)) =
      orig.getMem (W (stateAddr i+off)) :=
    (mv _).trans (a.rows _ (by unfold stateAddr; omega) (by unfold stateAddr; omega))
  obtain ⟨v',rv',pv',gv',mv',addr⟩ := load hs pv base (by omega) (eb := d.entry i)
    (by rw [read 8 (by decide)]; exact ptr) ((gv _ (by decide)).trans a.flag)
  obtain ⟨w,rw',pw,gw,mw,ra,len,ta,tc,eb,flag⟩ := call hs pv' ((gv' _ (by decide)).trans base) (by omega)
    (n := es.length) (eb := d.entry i) (by unfold countAt; rw [mv',read 24 le_rfl]; exact cnt) addr
  have sw : Saved w (d.entry i) tip es := saved.frame (d := d) cap fun p l r =>
    (mw _).trans ((mv' _).trans ((mv _).trans (a.slab i il ih (Sub.reflZ i) p l r)))
  obtain ⟨x,n,bill,rx,⟨px,gx,mx⟩,testEq,clean⟩ := sort_one hc.sort sw cap
    (geometry h il ih cap (by omega)) pw len ta tc eb flag
  have px' : x.pc = 0x34d4 := px.trans ra
  have hx2 : x.getReg .x2 = s.getReg .x2 :=
    (gx _ (by decide)).trans ((gw _ (by decide)).trans ((gv' _ (by decide)).trans (gv _ (by decide))))
  obtain ⟨y,k0,hk0,ry,py,gy,my⟩ := test hs hc px' (by rw [hx2]; exact a.low)
  have initial := (((rv.trans rv').trans rw').trans rx).trans ry
  have spend : MemEqOutside (edits d i) s y := by
    have wr : MemEqOutside (edits d i) w x := extend_range mx (by
      simp only [edits,List.forall_mem_cons,List.exists_mem_cons_iff,List.not_mem_nil,false_implies,
        implies_true,and_true,false_and,exists_false,or_false]; omega)
    exact fun p hp => (my p).trans ((wr p hp).trans ((mw p).trans ((mv' p).trans (mv p))))
  have sp := (gy .x2 (by decide)).trans hx2
  rw [if_congr testEq rfl rfl] at py
  split
  next uniq =>
    rw [if_pos uniq] at py
    have sx := clean (testEq.mpr uniq)
    have ent : EntAt x (d.entry i) j (record tip j (es.getD j default)) := by
      have e := sx.1 j (by simpa using sel)
      simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem sel] using e
    have p20 := (gy .x20 (by decide)).trans ((gx _ (by decide)).trans ((gw _ (by decide)).trans
      ((gv' _ (by decide)).trans slot)))
    have p21 := (gy .x21 (by decide)).trans ((gx _ (by decide)).trans ((gw _ (by decide)).trans addr))
    have idx : Index y i j := by
      unfold Index
      rw [my,mx,mw,mv',mv]
      · exact a.idx
      · rw [W,bv_ofNat_toNat_of_lt (by unfold cell; omega)]
        simp [cell]; omega
    obtain ⟨z1,r1,p1,g1,m1,x6,x7⟩ := index hs py (by omega) p20 p21 idx
    have ent' := ent.congr (n := es.length) (t := z1) (fun _ _ _ => (m1 _).trans (my _)) sel
    obtain ⟨z2,r2,p2,g2,m2,l,r,li,ri⟩ := value hs p1 x7 (h.1 i il ih).1
      (by unfold MEMORY_BYTES; omega) ent'
    obtain ⟨t,r3,p3,g3,m3,done⟩ := write hs p2 (by omega)
      ((g2 _ (by decide)).trans ((g1 _ (by decide)).trans p20)) ((g2 _ (by decide)).trans x6) l r ent.1.2.2
    have keep (q : Reg) (hq : q = .x2 ∨ q = .x8 ∨ q = .x18 ∨ q = .x19 ∨ q = .x26) :
        t.getReg q = s.getReg q := by
      rcases hq with rfl|rfl|rfl|rfl|rfl <;>
        exact (g3 _).trans ((g2 _ (by decide)).trans ((g1 _ (by decide)).trans ((gy _ (by decide)).trans
          ((gx _ (by decide)).trans ((gw _ (by decide)).trans ((gv' _ (by decide)).trans (gv _ (by decide))))))))
    refine ⟨t,_,?_,((initial.trans r1).trans r2).trans r3,
      Frame.of_row h il ih (keep _ (.inl rfl)) ?_,done,⟨(keep _ (by simp)).trans a.id,
        (keep _ (by simp)).trans a.table,(keep _ (by simp)).trans a.heap,(keep _ (by simp)).trans a.flag,
        by rw [keep _ (by simp)]; exact a.low⟩,
      (g3 _).trans li,(g3 _).trans ri,?_⟩
    · omega
    · exact fun p hp => (m3 p (fun r hr => hp r (by simp at hr; simp [hr]))).trans
        ((m2 p).trans ((m1 p).trans (spend p hp)))
    · rw [ri] at p3
      have lt := ent.2.2.2
      have iff0 : W (record tip j (es.getD j default)).ri = 0 ↔
          (record tip j (es.getD j default)).ri = 0 := by
        rw [← BitVec.toNat_inj,W,BitVec.toNat_ofNat,show (0 : Word).toNat = 0 from rfl]; omega
      simpa only [iff0] using p3
  next dup =>
    rw [if_neg dup] at py
    exact ⟨y,_,by omega,initial,Frame.of_row h il ih sp spend,py⟩

variable {d : WalkPlan} {orig s t u : MachineState} {i j : Nat} {im : Image}

def nodes : Tr → Nat
  | .tip _ => 1
  | .join _ _ l r => nodes l + nodes r + 1

def price (tr : Tr) := SFit.sortTree false tr + 48*nodes tr

theorem node_bound {layer : Fin 4} {tr : Tr} {k x : Nat} (loc : Located layer tr i k x) :
    nodes tr + 1 ≤ 2^(k+1) := by
  induction tr generalizing i k x with
  | tip =>
    rw [nodes,pow_succ]
    have := Nat.two_pow_pos k
    omega
  | join m n l r hl hr =>
    obtain ⟨pos,_,a,b⟩ := loc.join
    have l' := hl a
    have r' := hr b
    rw [Nat.sub_add_cancel pos] at l' r'
    rw [nodes,pow_succ]
    omega

def Check (im : Image) (d : WalkPlan) (orig : MachineState) (tr : Tr) (i : Nat)
    (st : PSt) (j : Nat) :=
  ∀ s, Ready d orig s i j →
    ∃ t k, k ≤ price tr ∧ Steps im s k k t ∧ Frame d i s t ∧
      (if st.twins then t.pc = stopPC else
        t.pc = 0x3534 ∧ At t i ∧ Placed t (st.pick j) i)

theorem pair (hs : Sel im) {tl tr : Tr} {l r : PSt} {x y : Nat}
    (il : 1 ≤ i) (ih : i < d.width)
    (L : Check im d orig tl (2*i) l x) (R : Check im d orig tr (2*i+1) r y)
    (pc : s.pc = 0x34a4) (a : At s (2*i)) (ix : Index s (2*i) x) (iy : Index s (2*i+1) y)
    (rows : Eqr orig s 0x40000 0x60000)
    (slab : ∀ k, 2 ≤ k → k < 2*d.width → Sub i k → i ≠ k → Slab d orig s k) :
    ∃ t k, k ≤ price tl + price tr + 12 ∧ Steps im s k k t ∧ Frame d i s t ∧ Slot s t i ∧
      (if l.twins || r.twins then t.pc = stopPC else
        t.pc = 0x3534 ∧ At t i ∧ Placed t (l.pick x) (2*i) ∧ Placed t (r.pick y) (2*i+1)) := by
  have b := d.bounds
  obtain ⟨v,n,bn,rn,fn,out⟩ := L s ⟨a,pc,ix,rows,fun k kl kh g =>
    slab k kl kh (g.upZ (e := 0) (by decide)) (by have := g.geZ; omega)⟩
  have sn := fn.heap i (by omega) (by intro sub; have := sub.geZ; omega)
  cases eq : l.twins
  · rw [eq,if_neg (by decide)] at out
    obtain ⟨u,ru,pu,au,su,mu⟩ := back hs out.1 (b := 0) (by decide) il (by omega) out.2.1
    have fu := fn.trans (Frame.same su mu)
    have sy := (fu.heap (2*i+1) (by omega) (fun g => Sub.neZ il g (Sub.reflZ _))).index iy
    have ready : Ready d orig u (2*i+1) y := by
      refine ⟨au,pu,sy,fun p a b => (fu.rows p a b).trans (rows p a b),?_⟩
      intro k kl kh g p lo hi
      have := g.geZ
      exact (fu.slab k kl kh (fun h => Sub.neZ il h g) p lo hi).trans
        (slab k kl kh (g.upZ (e := 1) (by decide)) (by omega) p lo hi)
    obtain ⟨w,m,bm,rm,fm,res⟩ := R u ready
    have f := (fu.up (e := 0) (by decide)).trans (fm.up (by decide))
    have sm : Slot s w i := fun p a b =>
      (fm.heap i (by omega) (by intro sub; have := sub.geZ; omega) p a b).trans
        ((mu _).trans (sn p a b))
    have both := (rn.trans ru).trans rm
    cases er : r.twins
    · rw [er,if_neg (by decide)] at res
      obtain ⟨t,rt,pt,at',st,mt⟩ := back hs res.1 (b := 1) (by decide) il (by omega) res.2.1
      refine ⟨t,_,by omega,both.trans rt,f.trans (Frame.same st mt),
        fun p l h => (mt _).trans (sm p l h),?_⟩
      simp only [Bool.false_or,Bool.false_eq_true,if_false]
      refine ⟨pt,at',out.2.2.move ?_,res.2.2.move fun _ _ _ _ _ _ => mt _⟩
      intro k kh g p lo hi
      exact (mt _).trans ((fm.heap k kh (Sub.neZ il g) p lo hi).trans (mu _))
    · rw [er,if_pos rfl] at res
      exact ⟨w,_,by omega,both,f,sm,res⟩
  · rw [eq,if_pos rfl] at out
    simpa only [Bool.true_or,if_true] using
      (show ∃ t k, k ≤ price tl + price tr + 12 ∧ Steps im s k k t ∧ Frame d i s t ∧ Slot s t i ∧
        t.pc = stopPC from ⟨v,n,by omega,rn,fn.up (e := 0) (by decide),sn,out⟩)

theorem check (hs : Sel im) (hc : Installed im 0x3560) (h : d.Valid) {ends : List (List Node)}
    (hd : d.Descriptors orig ends) {tr : Tr} {st : PSt} {k x : Nat}
    (rows : Rows d orig ends tr i k x) (data : Packed.TreeAt d orig tr i st)
    (ev : Even tr st) (idx : Indexed st) (room : Room tr) (il : 2 ≤ i)
    (sel : j < st.es.length) : Check im d orig tr i st j := by
  classical
  have b := d.bounds
  induction tr generalizing i j k x st with
  | tip n =>
    cases st with
    | join => exact data.elim
    | tip es =>
      intro s a
      obtain ⟨_,ih,cap,_⟩ := rows
      obtain ⟨t,q,bill,run,⟨frame,_⟩,res⟩ := row hs hc h il ih (cap.symm ▸ room.cap) a data.2
        (cap.symm ▸ ev) data.1 (hd.2 i il ih).2 sel
      rw [cap] at bill
      refine ⟨t,q,?_,run,frame,?_⟩
      · simp [price,SFit.sortTree,SFit.sortNode,nodes]; omega
      by_cases nd : (es.map PEnt.v).Nodup
      · rw [if_pos nd] at res
        simp only [PSt.twins,decide_eq_true nd,Bool.not_true,Bool.false_eq_true,if_false,PSt.pick]
        exact ⟨res.2.2.2.2,res.2.1,by omega,res.1⟩
      · rw [if_neg nd] at res
        simpa [PSt.twins,nd] using res
  | join m n l r hl hr =>
    cases st with
    | tip => exact data.elim
    | join es u v step qs =>
      intro s a
      obtain ⟨_,hi,cap,_,_,_,_,rl,rr⟩ := rows
      have ih : i < 2*d.width := by omega
      have limits : d.capacity i ≤ 10260 := cap.symm ▸ room.1
      obtain ⟨t,q,bill,run,⟨frame,other⟩,res⟩ := row hs hc h il ih limits a data.2.1
        (cap.symm ▸ ev.1) data.1 (hd.2 i il ih).2 sel
      rw [cap] at bill
      have cost : price (.join m n l r) = SFit.sortCost n + price l + price r + 48 := by
        simp [price,SFit.sortTree,SFit.sortNode,nodes]; omega
      by_cases nd : (es.map PEnt.v).Nodup
      · rw [if_pos nd] at res
        obtain ⟨wr,here,li,ri,pt⟩ := res
        let e := es.getD j default
        have ref := idx.2.1 e (getD_mem sel)
        obtain ⟨w,pre,pw,aw,sp,mem,xl,xr⟩ := descend hs (i := i) (l := e.li) (r := e.ri)
          (by simpa [record] using pt) here (by omega) li ri
        obtain ⟨fw,ow⟩ := frame.addRefs other h (by omega) hi sp mem
        have wri : Written w i j e.v := by
          apply wr.move
          intro p lo up
          apply mem
          unfold cell at *
          rw [bv_ofNat_toNat_of_lt (by omega)]
          simp; omega
        have lc := hl rl data.2.2.2.2.1 ev.2.2.2.1 idx.2.2.1 room.2.1 (by omega) ref.1
        have rc := hr rr data.2.2.2.2.2 ev.2.2.2.2 idx.2.2.2 room.2.2 (by omega) ref.2
        obtain ⟨z,k',budget,go,f,base,out⟩ := pair hs (i := i) (by omega) hi lc rc pw aw xl xr
          (fun p l r => (fw.rows p l r).trans (a.rows p l r))
          (fun j jl jh g ne p l r => (ow j jl jh ne p l r).trans (a.slab j jl jh g p l r))
        refine ⟨z,_,by omega,(run.trans pre).trans go,fw.trans f,?_⟩
        simp only [PSt.twins,decide_eq_true nd,Bool.not_true,Bool.false_or,PSt.pick]
        split at out <;> rename_i cond
        · rw [if_pos cond]; exact out
        · rw [if_neg cond]
          exact ⟨out.1,out.2.1,by omega,⟨j,wri.move base⟩,out.2.2⟩
      · refine ⟨t,q,by omega,run,frame,?_⟩
        rw [if_neg nd] at res
        simpa [PSt.twins,nd] using res

open OracleComp ShrincsGolfCandidate.S2769.Machine.Sr.Top

variable {im : Image} {s : MachineState} {J : Job}

theorem init (hs : Sel im) (hc : Installed im 0x3560) (pc : s.pc = twinPC) {x y : Nat}
    (xl : s.getReg .x24 = W (x+1)) (yr : s.getReg .x25 = W (y+1)) (low : (s.getReg .x2).toNat < 0xfa0000) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = 0x34a4 ∧ At t 2 ∧ Index t 2 x ∧ Index t 3 y ∧
      t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside [(0x60040,0x60080)] s t := by
  have j := jump hc.enter 0x1118 rfl pc
  let v := s.setPC 0x348c
  have run := symRun_sound binit (CodeAt.sub hs.link.code 1 6 (by decide)) v rfl (by
    simp only [Result.obligs,binit.res,Oblig.all])
  refine ⟨_,j.trans run,rfl,⟨rfl,rfl,rfl,rfl,low⟩,?_,?_,rfl,?_⟩
  · exact xl
  · exact yr
  · intro p hp
    have le : p.toNat < 0x60040 ∨ 0x60080 ≤ p.toNat := hp _ (List.mem_cons_self ..)
    have a : p ≠ 0x60058#64 := by rintro rfl; revert le; decide
    have b : p ≠ 0x60078#64 := by rintro rfl; revert le; decide
    simp only [Result.toState,SymState.toState_getMem,binit.res,memEval,Addr.eval,E.eval]
    change (if p = 0x60078#64 then _ else if p = 0x60058#64 then _ else _) = _
    rw [if_neg b,if_neg a]; rfl

/-- Yukon R-t1: the shared check's success leaves through the return dispatcher to 0x26d0. -/
theorem success (hs : Sel im) (hc : Installed im 0x3560) (pc : s.pc = 0x3534) (a : At s 1) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = 0x26d0 ∧ t.getReg .x10 = 1 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  have p := symRun_reloc Sr.TopE.Select.bdone rfl (CodeAt.sub hs.link.code 43 2 (by decide)) s
    (show s.pc = 0x3488+172 by rw [pc]; rfl) trivial
  let v := Sr.TopE.Select.bdone.res.st.toState s
    (Sr.TopE.Select.bdone.res.pc.eval s + ((0x3488+172)-4096#64))
  have pv : v.pc = 0x3488+204 := by
    simp only [v,SymState.toState_pc,Sr.TopE.Select.bdone.res,E.eval,CmpOp.eval,a.id]
    exact bv_reloc_off 0x3488 172 4128 204 rfl
  have q := symRun_reloc Sr.TopE.Select.bsuccess rfl (CodeAt.sub hs.link.code 51 1 (by decide)) v pv trivial
  let x := Sr.TopE.Select.bsuccess.res.st.toState v
    (Sr.TopE.Select.bsuccess.res.pc.eval v + ((0x3488+204)-4096#64))
  have px : x.pc = 0x3558 := bv_reloc_off 0x3488 204 4100 208 rfl
  obtain ⟨t,run,pt,g,m⟩ := Sr.TopE.Select.ret_lo hs.ret (CodeAt.sub hc.body 3 3 (by decide)) px
    (show (x.getReg .x2).toNat < 0xfa0000 from a.low)
  exact ⟨t,(p.trans q).trans run,pt,(g _ (by simp)).trans rfl,(g _ (by simp)).trans rfl,
    fun a => (m a).trans rfl⟩

private theorem offers {c : Ctx} {A : Judge} {k : Nat} {l r : PSt} (q : List (Nat × Nat))
    (n j : Nat) : PathInv (fun y => ∀ p a, y = .inl (some (p,a)) → p ∈ q)
      (offP c A k l r q n j) := by
  induction q generalizing n j with
  | nil => rw [offP]; intro p a eq; contradiction
  | cons p ps ih =>
    rw [offP]
    refine PathInv.bind (path_triv _) fun ans _ => ?_
    split
    · rintro _ _ eq; cases eq; exact List.mem_cons_self ..
    · split
      · intro _ _ eq; cases eq
      · exact PathInv.mono (ih _ _) fun y mem p a e => List.mem_cons_of_mem _ (mem p a e)

def FitsAnswer (tr : Tr) (y : Job.Answer) := ∀ p a, y = some (p,a) → FitPair tr p

theorem fit_full (c : Ctx) (A : Judge) (plain : Signer.Plain c) (tr : Tr) (k : Nat) :
    PathInv (FitsAnswer tr) (fullUP c A tr k) := by
  cases tr with
  | tip => rw [fullUP]; intro _ _ eq; contradiction
  | join m n l r =>
    have go (f n' j : Nat) (h : HalfP) (wl : Wf l h.l) (wr : Wf r h.r) (empty : h.q = []) :
        PathInv (FitsAnswer (.join m n l r)) (tryP c A m l r k f n' j h) := by
      induction f generalizing n' j h with
      | zero => rw [tryP]; intro _ _ eq; contradiction
      | succ f ih =>
        rw [tryP]
        have inv := fill_wf (b := m) (next_wf c plain l (k-1) 0) (next_wf c plain r (k-1) 1)
          (l.cap+r.cap) h h ⟨wl,wr,le_rfl,le_rfl,by simp [empty]⟩
        refine PathInv.bind inv ?_
        rintro ⟨ok,b⟩ hb
        dsimp only at hb ⊢
        split
        · refine PathInv.bind (offers _ _ _) ?_
          rintro ((_ | ⟨p,a⟩) | ⟨n2,j2⟩) mem
          · intro _ _ eq; contradiction
          · have hp := hb.q p (mem p a rfl)
            intro pair ans eq
            split at eq
            · contradiction
            · cases eq; exact ⟨hb.l.pick hp.1,hb.r.pick hp.2⟩
          · exact ih n2 j2 {b with q := []} hb.l hb.r rfl
        · intro _ _ eq; contradiction
    rw [fullUP]
    exact go _ _ _ _ (wf_init l) (wf_init r) rfl


variable {im : Image} {s : MachineState} {J : Job}

def ResultAt (J : Job) (t : MachineState) (y : Job.Answer) : Prop :=
  t.getReg .x2 = W J.F ∧
  match y with
  | none => t.pc = outPC ∧ t.getReg .x10 = 0
  | some (p,ans) => t.pc = 0x26d0 ∧ t.getReg .x10 = 1 ∧ PairAt t 0x60000 (htShape J.d.layer) p ∧
      WDigs t ((decodeHWotsTarget J.U.y J.U.cr ans).getD []) (htL J.U.y)

theorem allowance (v : J.Valid) :
    price J.l + price J.r + 25 ≤ SFit.sortBelow false (htShape J.d.layer) + 100000 := by
  have n := node_bound v.loc
  have cap := Nat.pow_le_pow_right (n := 2) (by decide) (show J.k+1 ≤ 11 by have := v.loc.1; omega)
  rw [nodes] at n
  rw [v.eq,SFit.sortBelow,price,price]
  omega

theorem finish_run (hs : Sel im) (hc : Installed im 0x3560) (link : Linked' im) (v : J.Valid)
    {y : Job.Answer} (exit : J.Exit s y) (fit : FitsAnswer (htShape J.d.layer) y) :
    ∃ t k, k ≤ SFit.sortBelow false (htShape J.d.layer) + 100000 ∧ Steps im s k k t ∧
      MemEqOutside (ranges J.d) s t ∧ ResultAt J t y := by
  obtain ⟨sp,⟨pc,fail,rfl⟩|hit⟩ := exit
  · exact ⟨s,0,Nat.zero_le _,Steps.refl _,MemEqOutside.refl _ _,sp,pc,fail⟩
  obtain ⟨pc,hd,l,r,p,ans,tl,tr,el,er,il,ir,x,y',xl,yr,⟨ds,dec,_,digits⟩,eq⟩ := hit
  have low : (s.getReg .x2).toNat < 0xfa0000 := by
    rw [sp]; simp only [W,BitVec.toNat_ofNat]; have := v.below; omega
  obtain ⟨u,pre,pu,au,ix,iy,su,mu⟩ := init hs hc pc xl yr low
  have bounds := J.d.bounds
  have clear : MemEqOutside (ranges J.d) s u :=
    extend_range mu fun _ hr => by
      rw [List.mem_singleton.mp hr]
      exact ⟨(0x60040,cell (2*J.d.width)),by simp [ranges],le_rfl,by dsimp [cell]; omega⟩
  obtain ⟨_,_,_,_,_,_,_,rl,rr⟩ := v.rows hd
  have rooms := children v
  have L := check hs hc v.plan hd rl tl el il rooms.1 (by decide) x
  have R := check hs hc v.plan hd rr tr er ir rooms.2 (by decide) y'
  have rows : Eqr s u 0x40000 0x60000 := Eqr.of_out mu (by decide) (by simp)
  have slab (k : Nat) (kl : 2 ≤ k) (kh : k < 2*J.d.width) : Slab J.d s u k := by
    have := (v.plan.1 k kl kh).2.1
    have := WalkPlan.entry_room v.plan kl kh
    have := (WalkPlan.bucket_room v.plan (i := 1) le_rfl (by omega)).2
    exact Eqr.of_out mu (by unfold MEMORY_BYTES; omega) (by simp; omega)
  obtain ⟨w,n,bill,run,fr,_,out⟩ := pair hs (i := 1) le_rfl (by omega) L R pu au ix iy rows
    (fun k a b _ _ => slab k a b)
  have budget := allowance v
  have frame := clear.trans fr.mem
  have sw := fr.sp.trans (su.trans sp)
  split at out <;> rename_i cond
  · rw [if_pos cond] at eq
    subst y
    obtain ⟨t,rt,pt,fail,g,m⟩ := exhausted' link out
    exact ⟨t,_,by omega,(pre.trans run).trans rt,fun q h => (m q).trans (frame q h),
      (g _ (by decide)).trans sw,pt,fail⟩
  · rw [if_neg cond] at eq
    obtain ⟨t,rt,pt,ok,st,mt⟩ := success hs hc out.1 out.2.1
    have final : MemEqOutside (ranges J.d) s t := fun q h => (mt q).trans (frame q h)
    have fitted := fit _ _ eq
    subst y
    refine ⟨t,_,by omega,(pre.trans run).trans rt,final,st.trans sw,pt,ok,
      ⟨fitted,Placed.output (out.2.2.1.move fun _ _ _ _ _ _ => mt _),
        Placed.output (out.2.2.2.move fun _ _ _ _ _ _ => mt _)⟩,?_⟩
    rw [dec,Option.getD_some]
    intro i hi
    have le := (by decide : ∀ l < 4, htL l ≤ 22) _ v.up.y.2
    refine (final _ ?_).trans (digits i hi)
    change ∀ r ∈ ranges J.d, (0x1260#64 + W (8*i)).toNat < r.1 ∨ r.2 ≤ (0x1260#64 + W (8*i)).toNat
    simp [ranges,W,BitVec.toNat_add]
    omega

def budget (J : Job) := J.work + (SFit.sortBelow false (htShape J.d.layer) + 100000)
def writes (J : Job) := J.writes ++ ranges J.d

theorem full_run (hs : Sel im) (hc : Installed im 0x3560) (link : Linked' im) (sh : Shared im) (v : J.Valid) (lower : J.d.layer.val < 3)
    (a : J.State s J.n SKIP_K) (pc : s.pc = restPC) (here : Here s 1)
    (initial : Packed.TreeAt J.d s (htShape J.d.layer) 1 (PSt.init (htShape J.d.layer))) :
    Amt im s (fullUP J.ctx J.judge (htShape J.d.layer) J.k) (budget J) fun t y _ calls =>
      MemEqOutside (writes J) s t ∧ ResultAt J t y ∧
      calls ≤ (htShape J.d.layer).lazyHard (fun _ => 1) J.k + mTop J.d.layer := by
  have fit := fit_full J.ctx J.judge (fun _ _ _ => rfl) (htShape J.d.layer) J.k
  have run := Wk.Amt.inv (Job.full_run' link sh v lower a pc here initial) fit
  rw [← bind_pure (fullUP ..)]
  refine Amt.bind run (Nat.le_add_right _ _) ?_
  rintro t y cost m bound ⟨⟨mem,exit,cap⟩,f⟩
  obtain ⟨u,n,bill,go,out,res⟩ := finish_run hs hc link v exit f
  refine (Amt.steps (k1 := n) (K := 0) go le_rfl le_rfl (Amt.pure ?_)).mono
    (by unfold budget; omega) (fun _ _ _ _ _ h => h)
  exact ⟨fun p hp => (out p fun r hr => hp r (List.mem_append_right _ hr)).trans
    (mem p fun r hr => hp r (List.mem_append_left _ hr)),res,cap⟩

theorem search_run (hs : Sel im) (hc : Installed im 0x3560) (link : Linked' im) (sh : Shared im) (v : J.Valid) (lower : J.d.layer.val < 3)
    (a : J.State s J.n SKIP_K) (pc : s.pc = restPC) (here : Here s 1)
    (zero : ∀ i, 1 ≤ i → i < 2*J.d.width →
      s.getMem (W (stateAddr i+24)) = 0 ∧ s.getMem (W (stateAddr i+32)) = 0)
    (clear : ∀ i < (J.d.clearEnd-J.d.bucket 1)/8, s.getMem (W (J.d.bucket 1+8*i)) = 0) :
    SimRun im s (fullUP J.ctx J.judge (htShape J.d.layer) J.k) (budget J) fun t y c =>
      MemEqOutside (writes J) s t ∧ ResultAt J t y ∧
      c.blocks ≤ (htShape J.d.layer).lazyHard (fun _ => 1) J.k + mTop J.d.layer ∧
      c.cycles + 1900000 ≤ SFit.lists J.d.layer + (130+104)*mTop J.d.layer + 14*13000 := by
  have run := full_run hs hc link sh v lower a pc here (WalkPlan.init_tree v.plan zero clear a.desc.1)
  refine SimRun.conseq run le_rfl ?_
  rintro t y c ⟨cost,le,_,cyc,mem,exit,blocks⟩ _
  refine ⟨mem,exit,blocks,?_⟩
  rw [v.entries,← (v.caps lower).1] at blocks
  have := v.room lower
  unfold budget at le
  unfold ORACLE_QUERY_RISCV_CYCLES at cyc
  omega


def setupCode : List (BitVec 32) := [
  0x00040937#32,0x00001b37#32,0x08700b93#32,0x00100413#32,0x04090493#32,
  0x00cb3423#32,0x9fdff06f#32]

def start (win : BitVec 32) (rest : List (BitVec 32)) :=
  win :: (clearCode ++ (setupCode ++ rest))

structure SearchAt (im : Image) (sp : Word) : Prop extends Installed im sp where
  retry : Linked' im
  clear : CodeAt im 0x26d4 clearCode
  setup : CodeAt im 0x26e0 setupCode

section
variable (resume batch : List (BitVec 32)) (main fail win : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte)

def image := signer resume batch main fail (start win rest) extra

theorem image_size (space : resume.length+batch.length = 53) :
    (image resume batch main fail win rest extra).byteSize =
      132300 + 4*rest.length + extra.length := by
  rw [image,size _ _ _ _ _ _ space,show (start win rest).length = 11+rest.length by
    simp [start,clearCode,setupCode]; omega]; omega

theorem image_valid (space : resume.length+batch.length = 53)
    (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 132300 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (image resume batch main fail win rest extra).Valid ⟨2754⟩ layout69 := by
  apply valid _ _ _ _ _ _ space he ha
  have len : (start win rest).length = 11+rest.length := by simp [start,clearCode,setupCode]; omega
  omega

theorem image_link (space : resume.length+batch.length = 53) (hb : 950+rest.length < 2^32) :
    let im := image resume batch main fail win rest extra
    SearchAt im (fallbackSort offerPre) ∧ Left.Marked im ∧ Guard.Blocks im ∧ CodeAt im 0x2414 Guard.pickCode ∧
    CodeAt im startPC [main] ∧ CodeAt im outPC [fail] ∧ CodeAt im 0x26d0 [win] ∧
    CodeAt im 0x26fc rest := by
  have len : (start win rest).length = 11+rest.length := by simp [start,clearCode,setupCode]; omega
  obtain ⟨inst,h,retry,guard,pick,enter,stop,c⟩ :=
    linked resume batch main fail (start win rest) extra space (by omega)
  refine ⟨⟨inst,retry.toLinked',CodeAt.sub c 1 3 (by omega),CodeAt.sub c 4 7 (by omega)⟩,
    h,guard,pick,enter,stop,CodeAt.sub c 0 1 (by omega),?_⟩
  have a := CodeAt.sub c 11 rest.length (by omega)
  rw [show (start win rest).drop 11 = rest from rfl,List.take_length] at a
  exact a
end

variable {im : Image} {s t : MachineState} {J : Job} {d : WalkPlan}

def count (d : WalkPlan) := (d.clearEnd-d.bucket 1)/8
def initCost (d : WalkPlan) := 3*count d+7

theorem clear_bounds (v : d.Valid) :
    0x700000 ≤ d.bucket 1 ∧ d.bucket 1%8 = 0 ∧ 0 < count d ∧
    d.bucket 1 + 8*count d = d.clearEnd ∧ d.clearEnd ≤ d.limit := by
  have b := d.bounds
  have le := WalkPlan.clear_le v
  have first := v.2 1 le_rfl (by omega)
  have last := (v.2 (d.width-1) (by omega) (by omega)).1
  have ha : d.clearEnd%8 = 0 := by unfold WalkPlan.clearEnd; omega
  have lo := (v.1 2 le_rfl (by omega)).2.1
  have mid := WalkPlan.entry_room v (i := 2) le_rfl (by omega)
  have z := (WalkPlan.bucket_end v (i := 1) le_rfl (by omega)).2
  unfold count
  omega

theorem init_cost (v : d.Valid) (lower : d.layer.val < 3) : initCost d ≤ 1769479 := by
  have := clear_bounds v
  have : d.limit = 0xb80000 := if_neg (by omega)
  unfold initCost
  omega

structure Input (J : Job) (s : MachineState) : Prop where
  rows : LinearRows J.d s
  ends : StagedEnds J.d s J.ends
  fix : OfferFix J.U s
  sp : s.getReg .x2 = W J.F
  offers : ub s 112 = W J.n
  skips : ub s 120 = W SKIP_K
  tree : s.getReg .x12 = W J.d.tree
  first : s.getReg .x6 = W (J.d.bucket 1)
  last : s.getReg .x7 = W J.d.clearEnd
  zero : ∀ i, 1 ≤ i → i < 2*J.d.width →
    s.getMem (W (stateAddr i+24)) = 0 ∧ s.getMem (W (stateAddr i+32)) = 0

shrincs_block bsetup := symRun {} setupCode 0x26e0#64 7

theorem setup_run (hc : SearchAt im 0x3560) (pc : s.pc = 0x26e0) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = restPC ∧ Here t 1 ∧ t.getReg .x22 = 0x1000 ∧
      t.getReg .x23 = 135 ∧ t.getReg .x2 = s.getReg .x2 ∧ t.getMem 0x1008 = s.getReg .x12 ∧
      ∀ p : Word, p ≠ 0x1008#64 → t.getMem p = s.getMem p := by
  have run := symRun_sound bsetup hc.setup s pc (by simp only [Result.obligs,bsetup.res,Oblig.all])
  refine ⟨_,run,rfl,⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,?_⟩
  intro p h
  change (if p = 0x1008#64 then _ else _) = _
  rw [if_neg h]; rfl

theorem prepare_run (hc : SearchAt im 0x3560) (v : J.Valid) (pc : s.pc = 0x26d4) (a : Input J s) :
    ∃ t, Steps im s (initCost J.d) (initCost J.d) t ∧ t.pc = restPC ∧ Here t 1 ∧
      J.State t J.n SKIP_K ∧ Packed.TreeAt J.d t (htShape J.d.layer) 1 (PSt.init (htShape J.d.layer)) ∧
      MemEqOutside (writes J) s t := by
  have b := J.d.bounds
  obtain ⟨lo,al,nz,len,le⟩ := clear_bounds v.plan
  obtain ⟨u,ru,pu,_,gu,zero,mu⟩ := clear_run hc.clear _ nz _ _ al
    (by unfold MEMORY_BYTES; omega) len s pc a.first a.last
  obtain ⟨t,rt,pt,here,packet,radix,sp,tree,mt⟩ := setup_run hc pu
  have out : MemEqOutside [(0x1000,0x1060),(0x700000,J.d.limit)] s t := by
    intro p hp
    have low : p.toNat < 0x1000 ∨ 0x1060 ≤ p.toNat := hp (0x1000,0x1060) (by simp)
    have high : p.toNat < 0x700000 ∨ J.d.limit ≤ p.toNat := hp (0x700000,J.d.limit) (by simp)
    rw [mt,mu]
    · simp; omega
    · rintro rfl; revert low; decide
  have keep (p : Nat) (l : 0x1060 ≤ p) (h : p < 0x700000) : t.getMem (W p) = s.getMem (W p) := by
    apply out
    rw [W,bv_ofNat_toNat_of_lt (by omega)]
    simp; omega
  have read (i : Nat) (hi : i < 2*J.d.width) (off : Nat) (h : off < 64) :
      t.getMem (W (stateAddr i+off)) = s.getMem (W (stateAddr i+off)) :=
    keep _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)
  have rows : RowFrame J.d s t := ⟨fun i hi off h _ => read i hi off h,
    fun p l h => keep p (by omega) (by omega)⟩
  have same (i : Nat) (hi : i ≤ 120) : ub t i = ub s i :=
    keep _ (by unfold UB; omega) (by unfold UB; omega)
  have f := a.fix
  have desc := rows.descriptors (a.rows.descriptors a.ends)
  refine ⟨t,ru.trans rt,pt,here,⟨desc,⟨(same _ (by decide)).trans f.hd,
    (same _ (by decide)).trans f.tree,(same _ (by decide)).trans f.z6,
    (same _ (by decide)).trans f.z7,(same _ (by decide)).trans f.cr,
    (same _ (by decide)).trans f.m,f.addr,?_⟩,sp.trans ((gu _ (by decide)).trans a.sp),
    (same _ (by decide)).trans a.offers,(same _ (by decide)).trans a.skips,
    tree.trans ((gu _ (by decide)).trans a.tree),here.base,packet,radix⟩,?_,?_⟩
  · apply ro_frame f.ro out
    simp [Survive.RO_FOLD_ODD]; omega
  · refine WalkPlan.init_tree v.plan ?_ ?_ desc.1
    · intro i il ih
      rw [read i ih 24 (by decide),read i ih 32 (by decide)]
      exact a.zero i il ih
    · intro i hi
      rw [mt,zero i hi]
      intro eq
      have h : J.d.bucket 1+8*i < 2^64 := by change i < count J.d at hi; omega
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt h] at eq
      change _ = 4104 at eq
      omega
  · exact fun p hp => out p fun r hr => hp r (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl <;> simp [writes,Job.writes])

theorem clear_search (hs : Sel im) (hc : SearchAt im 0x3560) (sh : Shared im) (v : J.Valid) (lower : J.d.layer.val < 3)
    (pc : s.pc = 0x26d4) (a : Input J s) :
    SimRun im s (fullUP J.ctx J.judge (htShape J.d.layer) J.k) (initCost J.d + budget J)
      fun t y c => MemEqOutside (writes J) s t ∧ ResultAt J t y ∧
        c.blocks ≤ (htShape J.d.layer).lazyHard (fun _ => 1) J.k + mTop J.d.layer ∧
        c.cycles + 130521 ≤ SFit.lists J.d.layer + (130+104)*mTop J.d.layer + 14*13000 := by
  obtain ⟨u,go,pu,here,state,initial,mu⟩ := prepare_run hc v pc a
  have run := full_run hs hc.toInstalled hc.retry sh v lower state pu here initial
  refine SimRun.conseq (SimRun.steps_then go run) le_rfl ?_
  rintro t y c ⟨c',⟨cost,le,_,cyc,mem,exit,blocks⟩,_,rfl⟩ _
  refine ⟨mu.trans mem,exit,by simpa only [ExecCost.add,Nat.zero_add] using blocks,?_⟩
  rw [v.entries,← (v.caps lower).1] at blocks
  have := v.room lower
  have := init_cost v.plan lower
  unfold budget at le
  unfold ORACLE_QUERY_RISCV_CYCLES at cyc
  simp only [ExecCost.add]
  omega

end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Twins


namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv Survive Sr.UO Sr.UO.Retry

namespace Survive.Link
set_option maxRecDepth 8000

/-- Layout E': Hole F1 (190w) ++ `Fold91.Unified.unifiedCode` (128w at 0x29f4) ++ Hole F2 (261w) ++ rest (579w exact!). -/
def lowerFolds (hole1 hole2 rest : List (BitVec 32)) :=
  hole1 ++ (Fold91.Unified.unifiedCode ++ (hole2 ++ rest))

theorem lower_length (hole1 hole2 rest : List (BitVec 32))
    (h1 : hole1.length = 190) (h2 : hole2.length = 261) :
    (lowerFolds hole1 hole2 rest).length = 579 + rest.length := by
  simp only [lowerFolds,List.length_append,Fold91.Unified.unified_length,h1,h2]
  omega

def lowerImage (resume batch : List (BitVec 32)) (main fail win : BitVec 32)
    (hole1 hole2 rest : List (BitVec 32)) (extra : List Byte) :=
  Twins.image resume batch main fail win (lowerFolds hole1 hole2 rest) extra

def foldEntry (l : Fin 4) : Word :=
  0x29f4#64 + BitVec.ofNat 64 (4 * Fold91.Unified.entryOff l false)

structure LowerAt (im : Image) : Prop where
  unified : CodeAt im 0x29f4 Fold91.Unified.unifiedCode

variable (resume batch : List (BitVec 32)) (main fail win : BitVec 32)
    (hole1 hole2 rest : List (BitVec 32)) (extra : List Byte)

theorem lower_size (space : resume.length+batch.length = 53)
    (h1 : hole1.length = 190) (h2 : hole2.length = 261) :
    (lowerImage resume batch main fail win hole1 hole2 rest extra).byteSize =
      134616 + 4*rest.length + extra.length := by
  rw [lowerImage,Twins.image_size _ _ _ _ _ _ _ space,lower_length _ _ _ h1 h2]; omega

theorem lower_valid (space : resume.length+batch.length = 53)
    (h1 : hole1.length = 190) (h2 : hole2.length = 261)
    (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 134616 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (lowerImage resume batch main fail win hole1 hole2 rest extra).Valid ⟨2754⟩ layout69 := by
  apply Twins.image_valid _ _ _ _ _ _ _ space he ha
  rw [lower_length _ _ _ h1 h2]; omega

theorem lower_link (space : resume.length+batch.length = 53)
    (h1 : hole1.length = 190) (h2 : hole2.length = 261)
    (hb : 1529+rest.length < 2^32) :
    let im := lowerImage resume batch main fail win hole1 hole2 rest extra
    LowerAt im ∧ CodeAt im 0x26fc hole1 ∧ CodeAt im 0x2bf4 hole2 ∧
    Twins.SearchAt im (fallbackSort offerPre) ∧ Left.Marked im ∧ Guard.Blocks im ∧
    CodeAt im 0x2414 Guard.pickCode ∧ CodeAt im Sr.UO.startPC [main] ∧
    CodeAt im outPC [fail] ∧ CodeAt im 0x26d0 [win] ∧ CodeAt im 0x3008 rest := by
  obtain ⟨search,mark,guard,pick,enter,stop,ok,code⟩ :=
    Twins.image_link resume batch main fail win (lowerFolds hole1 hole2 rest) extra space
      (by rw [lower_length _ _ _ h1 h2]; omega)
  unfold lowerFolds at code
  obtain ⟨c1,q⟩ := Fold91.split_code code
  rw [Fold91.next,h1] at q
  change CodeAt _ 0x29f4 _ at q
  obtain ⟨cu,q⟩ := Fold91.split_code q
  rw [Fold91.next,Fold91.Unified.unified_length] at q
  change CodeAt _ 0x2bf4 _ at q
  obtain ⟨c2,tail⟩ := Fold91.split_code q
  rw [Fold91.next,h2] at tail
  change CodeAt _ 0x3008 _ at tail
  exact ⟨⟨cu⟩,c1,c2,search,mark,guard,pick,enter,stop,ok,tail⟩

end Survive.Link

theorem sign_fold_code {resume batch : List (BitVec 32)} {main fail win : BitVec 32}
    {hole1 hole2 rest : List (BitVec 32)} {extra : List Byte}
    (space : resume.length+batch.length = 53)
    (h1 : hole1.length = 190) (h2 : hole2.length = 261)
    (hb : 1529+rest.length < 2^32) :
    CodeAt (Link.lowerImage resume batch main fail win hole1 hole2 rest extra)
      0x29f4 Survive.Fold91.Unified.unifiedCode :=
  (Link.lower_link resume batch main fail win hole1 hole2 rest extra space h1 h2 hb).1.unified

end ShrincsGolfCandidate.S2769.Machine

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Link
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Fold91
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

theorem LowerAt.leaf_return {im : Image} {l : Fin 4} {tree lf src dst : Nat}
    {s : MachineState} {co : List Nat} (hc : LowerAt im) (hl : l.val < 3)
    (space : Space src dst) (hlo : lf < htN l) (pc : s.pc = foldEntry l)
    (h : GenAt l tree lf src dst (startOf l co lf) 0 (fun _ _ => 0) s) :
    SimRun im s (htLeafM l tree lf co false) (Fold91.Unified.unifiedLeafSteps l false)
      fun t y k => t.pc = s.getReg .x1 &&& ~~~1#64 ∧ y.1.length = 3 ∧ y.2 = [] ∧
        (∀ i < 3, NodeAt t (BitVec.ofNat 64 (dst+24*i)) (y.1.getD i 0)) ∧
        Buffers l tree 0 (fun _ _ => 0) t ∧ RegsPreserved Trace.Compact.clob s t ∧
        MemEqOutside (genRange dst) s t ∧
        k.steps ≤ Fold91.Unified.unifiedLeafSteps l false ∧
        k.cycles ≤ Fold91.Unified.unifiedLeafCycles l false ∧
        k.calls = (Trace.Compact.plainPrice l (row91 l).size).calls ∧ k.blocks = k.calls :=
  Fold91.Unified.unified_ordinary_leaf_return hc.unified hl space hlo pc h

end ShrincsGolfCandidate.S2769.Machine.Survive.Link

namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv Survive Sr.UO Sr.UO.Retry

namespace Survive.Link
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

def savedFolds (rest : List (BitVec 32)) :=
  Fold91.Trace.flushCode ++ ([0x00008067#32] ++ rest)

theorem saved_length (rest : List (BitVec 32)) :
    (savedFolds rest).length = 2 + rest.length := by
  simp only [savedFolds,Fold91.Trace.flushCode,List.length_append,List.length_cons,List.length_nil]
  omega

def savedImage (resume batch : List (BitVec 32)) (main fail win : BitVec 32)
    (hole1 hole2 rest : List (BitVec 32)) (extra : List Byte) :=
  lowerImage resume batch main fail win hole1 hole2 (savedFolds rest) extra

def savedEntry (l : Fin 4) : Word :=
  0x29f4#64 + BitVec.ofNat 64 (4 * Fold91.Unified.entryOff l true)

structure SavedAt (im : Image) : Prop extends LowerAt im where
  flush : CodeAt im 0x3008 Fold91.Trace.flushCode
  done : CodeAt im 0x300c [0x00008067#32]

variable (resume batch : List (BitVec 32)) (main fail win : BitVec 32)
    (hole1 hole2 rest : List (BitVec 32)) (extra : List Byte)

theorem saved_size (space : resume.length+batch.length = 53)
    (h1 : hole1.length = 190) (h2 : hole2.length = 261) :
    (savedImage resume batch main fail win hole1 hole2 rest extra).byteSize =
      134624 + 4*rest.length + extra.length := by
  rw [savedImage,lower_size _ _ _ _ _ _ _ _ _ space h1 h2,saved_length]; omega

theorem saved_valid (space : resume.length+batch.length = 53)
    (h1 : hole1.length = 190) (h2 : hole2.length = 261)
    (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 134624 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (savedImage resume batch main fail win hole1 hole2 rest extra).Valid ⟨2754⟩ layout69 := by
  apply lower_valid _ _ _ _ _ _ _ _ _ space h1 h2 he ha
  rw [saved_length]; omega

theorem saved_link (space : resume.length+batch.length = 53)
    (h1 : hole1.length = 190) (h2 : hole2.length = 261)
    (hb : 1531+rest.length < 2^32) :
    let im := savedImage resume batch main fail win hole1 hole2 rest extra
    SavedAt im ∧ CodeAt im 0x26fc hole1 ∧ CodeAt im 0x2bf4 hole2 ∧
    Twins.SearchAt im (fallbackSort offerPre) ∧ Left.Marked im ∧ Guard.Blocks im ∧
    CodeAt im 0x2414 Guard.pickCode ∧ CodeAt im Sr.UO.startPC [main] ∧
    CodeAt im outPC [fail] ∧ CodeAt im 0x26d0 [win] ∧ CodeAt im 0x3010 rest := by
  obtain ⟨lower,c1,c2,search,mark,guard,pick,enter,stop,ok,code⟩ :=
    lower_link resume batch main fail win hole1 hole2 (savedFolds rest) extra space h1 h2
      (by rw [saved_length]; omega)
  unfold savedFolds at code
  obtain ⟨flush,q⟩ := Fold91.split_code code
  obtain ⟨done,tail⟩ := Fold91.split_code q
  exact ⟨⟨lower,flush,done⟩,c1,c2,search,mark,guard,pick,enter,stop,ok,tail⟩

end Survive.Link

variable {resume batch : List (BitVec 32)} {main fail win : BitVec 32}
    {hole1 hole2 rest : List (BitVec 32)} {extra : List Byte}

theorem sign_saved_code (space : resume.length+batch.length = 53)
    (h1 : hole1.length = 190) (h2 : hole2.length = 261)
    (hb : 1531+rest.length < 2^32) :
    CodeAt (Link.savedImage resume batch main fail win hole1 hole2 rest extra)
      0x29f4 Survive.Fold91.Unified.unifiedCode :=
  (Link.saved_link resume batch main fail win hole1 hole2 rest extra space h1 h2 hb).1.unified

theorem sign_top_flush (space : resume.length+batch.length = 53)
    (h1 : hole1.length = 190) (h2 : hole2.length = 261)
    (hb : 1531+rest.length < 2^32) :
    ∃ entry : Word, CodeAt (Link.savedImage resume batch main fail win hole1 hole2 rest extra)
      entry Fold91.Trace.flushCode :=
  ⟨_,(Link.saved_link resume batch main fail win hole1 hole2 rest extra space h1 h2 hb).1.flush⟩

end ShrincsGolfCandidate.S2769.Machine

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2769.Scheme
open Survive Survive.Link Packed

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

abbrev W := BitVec.ofNat 64

/-- Write the parent WOTS packet and budgets, then transfer to the bucket
clear. x12 still holds the child tree for all non-root queries.
Yukon R-s (idea: Yukon K5): words 0..1 dispatch on sp (the top search, sp = 0xfa0000, goes on to the
bucket clear at 0x320c), and the last two stores sit in `callRest` at 0x3190, reached by word 11 (x27 is dead on
the top path). -/
def callCode : List (BitVec 32) := [
  0x00fa0db7#32,0x17b17c63#32,0x00005db7#32,0x900d8d93#32,
  0x00d00f93#32,0x00adb023#32,0x00bdb423#32,0x020db823#32,
  0x020dbc23#32,0x07cdb023#32,0x07ddb423#32,0x0d40006f#32]

/-- Yukon R-s: the call's last two stores and its jump to 0x26d4 (at 0x3190). -/
def callRest : List (BitVec 32) := [0x07edb823#32,0x07fdbc23#32,0xd3cff06f#32]

/-- Layout E': the signer's paths block head (words 0..14 and `jal 0x2c38`), at 0x319c. -/
def pathHeadWords : List (BitVec 32) := [
  0x000012b7#32,0x1182b303#32,0x00531313#32,0x000039b7#32,0x0a098993#32,0x006989b3#32,
  0x0602b823#32,0x0602bc23#32,0x0802b023#32,0x0802b423#32,0x0a028413#32,0x00002a37#32,
  0xa20a0a13#32,0x00028b13#32,0x0001abb7#32,0xa61ff06f#32]

/-- Yukon R-s2 (idea: Yukon K5; layout survey: unit W): the signer's rank extraction words 9..20
(`ranksCode.drop 9`), at 0x31dc. -/
def ranksTailWords : List (BitVec 32) := [
  0x00935313#32,0x03080f13#32,0x06080f93#32,0x02737e33#32,0x02735333#32,0x01c83023#32,
  0x00880813#32,0xffe868e3#32,0x0182b303#32,0x030f0f13#32,0xfff862e3#32,0x00008067#32]

/-- Yukon R-s: the top copy of `Setup.topProgram` jumps to the shared `Setup.program` at 0x3010; its other
31 program words hold `callRest`, the paths head and (Yukon R-s2) the rank words 9..20. -/
def topBody : List (BitVec 32) :=
  0xe85ff06f#32 :: (callRest ++ (pathHeadWords ++ (ranksTailWords ++
    (Packed.clearCode ++ Setup.topCode))))

shrincs_block callTest := symRun {} (callCode.take 2) 0x3090#64 2
shrincs_block callBlock := symRun { noAlias := true } (callCode.drop 2) 0x3098#64 10
shrincs_block callTail := symRun { noAlias := true } callRest 0x3190#64 3

structure Parent (s : MachineState) (U : Up) : Prop where
  header : s.getReg .x10 = W (TAG_H_WOTS + U.y * 2^8 + U.lf * 2^12)
  tree : s.getReg .x11 = W U.tree
  carry : s.getReg .x28 = W U.cr
  metadata : s.getReg .x29 = W U.m
  addr : U.m = RO_META + 128*U.y
  ro : Survive.RodataAt s

variable {im : Image} {s t : MachineState} {J : Job}

theorem call_test (hc : CodeAt im 0x3090 callCode) (pc : s.pc = 0x3090) :
    ∃ t, Steps im s 2 2 t ∧
      t.pc = (if (s.getReg .x2).ult 0xfa0000#64 then 0x3098#64 else 0x320c#64) ∧
      RegsPreserved [.x27] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im 0x3090 (callCode.take 2) := by simpa using CodeAt.sub hc 0 2 (by decide)
  refine ⟨_,symRun_sound callTest c s pc trivial,?_,SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _⟩
  rw [Result.toState,SymState.toState_pc]
  change (if (!(s.getReg .x2).ult 0xfa0000#64) = true then 12812#64 else 12440#64) = _
  generalize (s.getReg .x2).ult 0xfa0000#64 = b
  cases b <;> rfl

theorem call_run (hc : CodeAt im 0x3090 callCode) (hr : CodeAt im 0x3190 callRest) (pc : s.pc = 0x3090)
    (lt : (s.getReg .x2).ult 0xfa0000#64 = true)
    {U : Up} {n : Nat} (a : Parent s U) (num : s.getReg .x30 = W n) :
    ∃ t, Steps im s 15 15 t ∧ t.pc = 0x26d4 ∧ RegsPreserved [.x27,.x31] s t ∧
      MemEqOutside [(UB,UB+128)] s t ∧ OfferFix U t ∧
      ub t 112 = W n ∧ ub t 120 = W SKIP_K := by
  obtain ⟨s1,r1,p1,g1,m1⟩ := call_test hc pc
  rw [if_pos lt] at p1
  have hB : CodeAt im 0x3098 (callCode.drop 2) := CodeAt.sub hc 2 10 (by decide)
  have r2 := symRun_sound callBlock hB s1 p1 (by
    simp only [Result.obligs,callBlock.res,Oblig.all])
  let s2 := callBlock.res.toState s1
  have e27 : s2.getReg .x27 = 0x4900#64 := rfl
  have r3 := symRun_sound callTail hr s2 rfl (by
    simp only [Result.obligs,callTail.res,Oblig.all]
    refine ⟨?_,?_⟩ <;> simp only [Oblig.holds,Addr.eval,E.eval,e27] <;> decide)
  let t := callTail.res.toState s2
  have mB : MemEqOutside [(UB,UB+128)] s1 s2 := by
    intro p h
    have low : p.toNat < UB ∨ UB+128 ≤ p.toNat := h _ (List.mem_cons_self ..)
    rw [show s2 = callBlock.res.toState s1 by rfl,Result.toState,SymState.toState_getMem,memEval_eq_of_ne]
    intro kv he
    simp only [callBlock.res,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> intro eq <;> subst p <;>
      simp only [Addr.eval] at low <;> revert low <;> decide
  have mC : MemEqOutside [(UB,UB+128)] s2 t := by
    intro p h
    have low : p.toNat < UB ∨ UB+128 ≤ p.toNat := h _ (List.mem_cons_self ..)
    rw [show t = callTail.res.toState s2 by rfl,Result.toState,SymState.toState_getMem,memEval_eq_of_ne]
    intro kv he
    simp only [callTail.res,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl <;> intro eq <;> subst p <;>
      simp only [Addr.eval,E.eval,e27] at low <;> revert low <;> decide
  have m : MemEqOutside [(UB,UB+128)] s t := fun p h => (mC p h).trans ((mB p h).trans (m1 p))
  have g2 : RegsPreserved [.x27,.x31] s1 s2 := SymState.regsPreserved rfl s1 _
  have g3 : RegsPreserved [] s2 t := SymState.regsPreserved rfl s2 _
  have keep (r : Reg) (hr : r ≠ .x27) : s1.getReg r = s.getReg r := g1 r (by simp [hr])
  refine ⟨t,(r1.trans r2).trans r3,rfl,?_,m,⟨?_,?_,rfl,rfl,?_,?_,a.addr,?_⟩,?_,rfl⟩
  · intro r hr
    have h27 : r ≠ .x27 := fun e => hr (by simp [e])
    have h31 : r ≠ .x31 := fun e => hr (by simp [e])
    exact (g3 r (by simp)).trans ((g2 r (by simp [h27,h31])).trans (keep r h27))
  · exact (keep .x10 (by decide)).trans a.header
  · exact (keep .x11 (by decide)).trans a.tree
  · exact (keep .x28 (by decide)).trans a.carry
  · exact (keep .x29 (by decide)).trans a.metadata
  · apply ro_frame a.ro m
    simp [UB,RO_FOLD_ODD]
  · exact (keep .x30 (by decide)).trans num

/-- Yukon R-s: the top search (sp ≥ 0xfa0000) leaves the call's dispatch for the bucket clear at 0x320c. -/
theorem call_top (hc : CodeAt im 0x3090 callCode) (pc : s.pc = 0x3090)
    (ge : 0xfa0000 ≤ (s.getReg .x2).toNat) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = 0x320c ∧ RegsPreserved [.x27] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t,r,p,g,m⟩ := call_test hc pc
  rw [if_neg (by simp [BitVec.ult]; omega)] at p
  exact ⟨t,r,p,g,m⟩

theorem input (hc : CodeAt im 0x3090 callCode) (hr : CodeAt im 0x3190 callRest) (pc : s.pc = 0x3090)
    (lt : (s.getReg .x2).ult 0xfa0000#64 = true)
    (a : Parent s J.U) (num : s.getReg .x30 = W J.n)
    (rows : LinearRows J.d s) (ends : StagedEnds J.d s J.ends)
    (sp : s.getReg .x2 = W J.F) (tree : s.getReg .x12 = W J.d.tree)
    (first : s.getReg .x6 = W (J.d.bucket 1)) (last : s.getReg .x7 = W J.d.clearEnd)
    (zero : ∀ i, 1 ≤ i → i < 2*J.d.width →
      s.getMem (W (stateAddr i+24)) = 0 ∧ s.getMem (W (stateAddr i+32)) = 0) :
    ∃ t, Steps im s 15 15 t ∧ t.pc = 0x26d4 ∧
      MemEqOutside [(UB,UB+128)] s t ∧ Twins.Input J t := by
  obtain ⟨t,run,pt,gt,mem,fix,offers,skips⟩ := call_run hc hr pc lt a num
  have b := J.d.bounds
  have row (i : Nat) (ih : i < 2*J.d.width) (x : Nat) (hx : x < 64) :
      t.getMem (BitVec.ofNat 64 (stateAddr i+x)) = s.getMem (BitVec.ofNat 64 (stateAddr i+x)) := by
    apply mem
    rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp [UB,stateAddr]; omega
  have base (i : Nat) (ih : i < 2*J.d.width) :
      t.getMem (BitVec.ofNat 64 (stateAddr i)) = s.getMem (BitVec.ofNat 64 (stateAddr i)) := row i ih 0 (by decide)
  refine ⟨t,run,pt,mem,⟨⟨?_,?_,?_⟩,⟨ends.size,?_⟩,fix,(gt _ (by decide)).trans sp,offers,skips,
    (gt _ (by decide)).trans tree,(gt _ (by decide)).trans first,(gt _ (by decide)).trans last,?_⟩⟩
  · intro i il ih
    rw [base i ih,row i ih 8 (by decide)]; exact rows.slots i il ih
  · intro i il ih
    dsimp only
    rw [row i ih 16 (by decide),row i ih 40 (by decide)]; exact rows.tip i il ih
  · intro i il ih
    obtain ⟨c,m,r,z,h⟩ := rows.join i il ih
    have hi : i < 2*J.d.width := by omega
    rw [row i hi 40 (by decide),row i hi 16 (by decide)]
    refine ⟨c,m,⟨r.align,r.bound,?_,?_,?_⟩,z,h⟩
    · rw [base i hi]; exact r.modulus
    · rw [row i hi 8 (by decide)]; exact r.buckets
    · rw [row i hi 48 (by decide)]; exact r.radix
  · intro lf hl j hj
    have keep (d : Nat) (hd : d ≤ 16) :
        t.getMem (W (0xd4000+72*lf+24*j)+W d) = s.getMem (W (0xd4000+72*lf+24*j)+W d) := by
      apply mem
      rw [W,← BitVec.ofNat_add,bv_ofNat_toNat_of_lt (by omega)]
      simp [UB]; omega
    obtain ⟨x,y,z⟩ := ends.mem lf hl j hj
    have e := keep 0 (by decide)
    simp only [W,BitVec.add_zero] at e
    exact ⟨e.trans x,(keep 8 (by decide)).trans y,(keep 16 (by decide)).trans z⟩
  · intro i il ih
    rw [Twins.W,row i ih 24 (by decide),row i ih 32 (by decide)]
    exact zero i il ih

end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Lower

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2769.Scheme
open Survive Survive.Link Packed

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

def books := Setup.book 0 ++ (Setup.book 1 ++ (Setup.book 2 ++ Setup.book 3))

def offset (l : Fin 4) : Nat := match l.val with
  | 0 => 0 | 1 => 672 | 2 => 1600 | _ => 2272

def addr (l : Fin 4) := RO_SEARCH_F - 3136 + offset l

theorem books_length : books.length = 3136 := by
  simp only [books,List.length_append,Setup.book_length]; rfl

theorem addr_ok (l : Fin 4) :
    addr l % 8 = 0 ∧ 0x60000 ≤ addr l ∧ addr l + (Setup.book l).length ≤ MEMORY_BYTES := by
  rw [Setup.book_length]
  fin_cases l <;> decide

private theorem slice {a n z : Nat} {xs ys : List Byte} {s : MachineState}
    (h : DataAt xs a s) (ha : a+n = z) (hn : n%8 = 0)
    (part : xs.drop n = ys) : DataAt ys z s := by
  subst ys z
  intro i hi
  rw [List.length_drop] at hi
  have hw := h (n/8+i) (by omega)
  rw [show 8*(n/8+i) = n+8*i by omega,← Nat.add_assoc,← List.drop_drop] at hw
  exact hw

theorem loaded {body : List (BitVec 32)} {extra : List Byte} {s : MachineState}
    (he : extra.length ≤ 60640) (ha : extra.length%16 = 0)
    (h : DataAt (convertImage body (extra ++ books)).data
      (dataBase (convertImage body (extra ++ books))) s) (l : Fin 4) :
    DataAt (Setup.book l) (addr l) s := by
  have len : (extra ++ books).length = extra.length+3136 := by rw [List.length_append,books_length]
  obtain ⟨_,_,_,pos,_⟩ := Link.linked (conversions body) (extra ++ books) (by omega) (by omega)
  let a := dataBase (convertImage body (extra ++ books))
  change a+74624+(extra ++ books).length = RO_SEARCH_F at pos
  let pre := (Ntt.data ++ List.replicate 8 (0 : Byte)) ++ extra
  have size : pre.length = 74624+extra.length := by
    rw [List.length_append,List.length_append,List.length_replicate,Ntt.data_length]
  let rest := fTables ++ (offerBytes ++ verifyData)
  have tail : DataAt (books ++ rest) (RO_SEARCH_F - 3136) s := by
    apply slice (n := pre.length) h (by change a+pre.length = _; omega) (by omega)
    change (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ ((extra ++ books) ++ fTables)) ++
      (offerBytes ++ verifyData)).drop pre.length = _
    rw [← List.append_assoc (Ntt.data ++ _) (extra ++ books),
        ← List.append_assoc (Ntt.data ++ _) extra, List.append_assoc pre books fTables,
        List.append_assoc pre, List.drop_left,List.append_assoc]
  have atBook : DataAt (Setup.book l ++ (books.drop (offset l+(Setup.book l).length) ++ rest))
      (addr l) s := by
    apply slice (n := offset l) tail rfl (by fin_cases l <;> decide)
    have h0 : (Setup.book 0).length = 672 := rfl
    have h1 : (Setup.book 1).length = 928 := rfl
    have h2 : (Setup.book 2).length = 672 := rfl
    have h3 : (Setup.book 3).length = 864 := rfl
    have part : ∃ u v, books = u ++ (Setup.book l ++ v) ∧ u.length = offset l := by
      fin_cases l
      · exact ⟨[],_,rfl,rfl⟩
      · exact ⟨Setup.book 0,_,rfl,h0⟩
      · exact ⟨Setup.book 0 ++ Setup.book 1,Setup.book 3,by simp [books,List.append_assoc],by rw [List.length_append,h0,h1]; rfl⟩
      · exact ⟨Setup.book 0 ++ (Setup.book 1 ++ Setup.book 2),[],by simp [books,List.append_assoc],
          by rw [List.length_append,List.length_append,h0,h1,h2]; rfl⟩
    obtain ⟨u,v,eq,sz⟩ := part
    rw [eq,← sz,List.append_assoc,List.drop_left,← List.drop_drop,List.drop_left,List.drop_left,List.append_assoc]
  intro i hi
  have r := atBook i (by rw [List.length_append]; omega)
  rw [List.drop_append_of_le_length hi.le,List.take_append_of_le_length (by
    rw [List.length_drop]; have := Setup.book_length l; omega)] at r
  exact r

open Survive.Fold91.Trace.TopLoop (Sites)

def topArgs : List (BitVec 32) := [0x00ff31b7#32,0x25018193#32,0x00000613#32]
/-- Yukon R-e (idea: RKursatV, submission 9f8877ef): the walk's two exit slots jump to the dispatchers
D0/D8 in the lower search's old walk words; the word between them never runs. -/
def exhausted : List (BitVec 32) := Retry.slotCode

/-- Layout E': `hopCode'` at 0x3474 (`jal x0, 0x2c2c`) and `dispCode'` at 0x2c2c (in Hole F2). -/
def hopCode' : List (BitVec 32) := [0xfb8ff06f#32]
def dispCode' : List (BitVec 32) := [0x00f91337#32, 0xac6166e3#32, 0x6040006f#32]

shrincs_block hopBlock' := symRun {} hopCode' 0x3474#64 1
shrincs_block dispTest' := symRun {} (dispCode'.take 2) 0x2c2c#64 2
shrincs_block dispBack' := symRun {} (dispCode'.drop 2) 0x2c34#64 1

theorem loop_back_disp' {im : Image} (hop : CodeAt im 0x3474 hopCode')
    (disp : CodeAt im 0x2c2c dispCode') : LoopBack im 0x3238 := by
  intro s hp sp
  have ru : Steps im s 1 1 (hopBlock'.res.toState s) :=
    symRun_sound hopBlock' hop s (by rw [hp]; rfl) trivial
  have pu : (hopBlock'.res.toState s).pc = 0x2c2c := rfl
  have gu : RegsPreserved [] s (hopBlock'.res.toState s) := SymState.regsPreserved rfl s _
  have c1 : CodeAt im 0x2c2c (dispCode'.take 2) := by simpa using CodeAt.sub disp 0 2 (by decide)
  have rv : Steps im (hopBlock'.res.toState s) 2 2 (dispTest'.res.toState (hopBlock'.res.toState s)) :=
    symRun_sound dispTest' c1 (hopBlock'.res.toState s) pu trivial
  let v := dispTest'.res.toState (hopBlock'.res.toState s)
  have gv : RegsPreserved [.x6] (hopBlock'.res.toState s) v := SymState.regsPreserved rfl _ _
  have nl : ¬ ((hopBlock'.res.toState s).getReg .x2).ult 0xf91000#64 = true := by
    rw [gu _ (by simp)]; simp [BitVec.ult]; omega
  have pv : v.pc = 0x2c34 := by
    change (if ((hopBlock'.res.toState s).getReg .x2).ult 0xf91000#64 then 0x26fc#64 else 0x2c34#64) = 0x2c34#64
    rw [if_neg nl]
  have c2 : CodeAt im 0x2c34 (dispCode'.drop 2) := CodeAt.sub disp 2 1 (by decide)
  have rw' : Steps im v 1 1 (dispBack'.res.toState v) := symRun_sound dispBack' c2 v pv trivial
  refine ⟨_,4,le_rfl,(ru.trans rv).trans rw',rfl,?_,?_⟩
  · have gw : RegsPreserved [] v (dispBack'.res.toState v) := SymState.regsPreserved rfl v _
    exact fun r hr => (gw r (by simp)).trans ((gv r hr).trans (gu r (by simp)))
  · intro a
    exact (SymState.memEq_of_nil rfl v _ a).trans ((SymState.memEq_of_nil rfl _ _ a).trans (SymState.memEq_of_nil rfl s _ a))

def bodyCode (rest : List (BitVec 32)) :=
  Setup.program ++ (callCode ++ (Fold91.Trace.TopLoop.code ++
    (topArgs ++ (topBody ++ (walkBody ++ (hopCode' ++ (exhausted ++ rest)))))))

structure At (im : Image) (sp : Word) : Prop where
  folds : SavedAt im
  search : Twins.SearchAt im sp
  init : CodeAt im 0x3010 Setup.program
  call : CodeAt im 0x3090 callCode
  cache : CodeAt im 0x30c0 Fold91.Trace.TopLoop.code
  args : CodeAt im 0x3180 topArgs
  /-- Yukon R-s: the top copy jumps to `Setup.program`; it holds `callRest` and the paths head. -/
  top : CodeAt im 0x318c topBody
  walk : CodeAt im 0x3238 walkBody
  /-- Layout E': the walk's word 143 jumps to the sp dispatcher at 0x2c2c. -/
  hop : CodeAt im 0x3474 hopCode'
  miss : CodeAt im 0x3478 exhausted

/-- Yukon R-s: `callRest` at 0x3190, inside the top copy. -/
theorem At.rest {im : Image} {sp : Word} (h : At im sp) : CodeAt im 0x3190 callRest :=
  CodeAt.sub h.top 1 3 (by decide)

/-- Yukon R-s: the signer's paths head at 0x319c, inside the top copy. -/
theorem At.pathHead {im : Image} {sp : Word} (h : At im sp) : CodeAt im 0x319c pathHeadWords :=
  CodeAt.sub h.top 4 16 (by decide)

/-- Yukon R-s2: the signer's rank words 9..20 at 0x31dc, inside the top copy. -/
theorem At.ranksTail {im : Image} {sp : Word} (h : At im sp) : CodeAt im 0x31dc ranksTailWords :=
  CodeAt.sub h.top 20 12 (by decide)

section
variable (resume batch : List (BitVec 32)) (main fail win : BitVec 32)
    (hole1 hole2 rest : List (BitVec 32)) (extra : List Byte)

def image := savedImage resume batch main fail win hole1 hole2 (bodyCode rest) (extra ++ books)

theorem length : (bodyCode rest).length = 285+rest.length := by
  simp only [bodyCode,List.length_append,walkBody_length,show hopCode'.length = 1 from rfl,
    show Fold91.Trace.TopLoop.code.length = 48 from rfl,show topArgs.length = 3 from rfl,
    show exhausted.length = 3 from rfl,show Setup.program.length = 32 from rfl,
    show callCode.length = 12 from rfl,show topBody.length = 43 from rfl]
  omega

theorem size (space : resume.length+batch.length = 53)
    (h1 : hole1.length = 190) (h2 : hole2.length = 261) :
    (image resume batch main fail win hole1 hole2 rest extra).byteSize = 138900 + 4*rest.length + extra.length := by
  rw [image,saved_size _ _ _ _ _ _ _ _ _ space h1 h2,length,List.length_append,books_length]; omega

theorem valid (space : resume.length+batch.length = 53)
    (h1 : hole1.length = 190) (h2 : hole2.length = 261)
    (he : extra.length ≤ 60640)
    (ha : extra.length%16 = 0) (hb : 138900 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (image resume batch main fail win hole1 hole2 rest extra).Valid ⟨2754⟩ layout69 := by
  apply saved_valid _ _ _ _ _ _ _ _ _ space h1 h2 <;> rw [List.length_append,books_length]
  · omega
  · omega
  rw [length]; omega

theorem linked (space : resume.length+batch.length = 53)
    (h1 : hole1.length = 190) (h2 : hole2.length = 261)
    (hb : 1816+rest.length < 2^32) :
    let im := image resume batch main fail win hole1 hole2 rest extra
    At im (fallbackSort offerPre) ∧ CodeAt im 0x26fc hole1 ∧ CodeAt im 0x2bf4 hole2 ∧
    Left.Marked im ∧ Guard.Blocks im ∧ CodeAt im 0x2414 Guard.pickCode ∧
    CodeAt im Sr.UO.startPC [main] ∧ CodeAt im outPC [fail] ∧ CodeAt im 0x26d0 [win] ∧
    CodeAt im 0x3484 rest := by
  obtain ⟨folds,c1,c2,search,mark,guard,pick,enter,stop,ok,code⟩ :=
    saved_link resume batch main fail win hole1 hole2 (bodyCode rest) (extra ++ books) space h1 h2
      (by rw [length]; omega)
  unfold bodyCode at code
  obtain ⟨init,q⟩ := Fold91.split_code code
  obtain ⟨call,q⟩ := Fold91.split_code q
  obtain ⟨cache,q⟩ := Fold91.split_code q
  obtain ⟨args,q⟩ := Fold91.split_code q
  obtain ⟨top,q⟩ := Fold91.split_code q
  obtain ⟨walk,q⟩ := Fold91.split_code q
  obtain ⟨hop,q⟩ := Fold91.split_code q
  obtain ⟨miss,tail⟩ := Fold91.split_code q
  exact ⟨⟨folds,search,init,call,cache,args,top,walk,hop,miss⟩,c1,c2,mark,guard,pick,enter,stop,ok,tail⟩

theorem retry_linked (space : resume.length+batch.length = 53)
    (h1 : hole1.length = 190) (h2 : hole2.length = 261)
    (hb : 1816+rest.length < 2^32) :
    Retry.Linked (image resume batch main fail win hole1 hole2 rest extra) :=
  (Twins.linked resume batch main fail
    (Twins.start win (lowerFolds hole1 hole2 (savedFolds (bodyCode rest))))
    (extra ++ books) space
    (by
      have hstart : (Twins.start win (lowerFolds hole1 hole2 (savedFolds (bodyCode rest)))).length =
          11 + (lowerFolds hole1 hole2 (savedFolds (bodyCode rest))).length := by
        simp [Twins.start,clearCode,Twins.setupCode]; omega
      rw [hstart, lower_length _ _ _ h1 h2, saved_length, length]; omega)).2.2.1

end

open ShrincsGolfCandidate.S2795.Machine.Specs

def writes (J : Job) := (UB,UB+128) :: Twins.writes J

theorem keep_offer {s t : MachineState} {J : Job} (v : J.Valid)
    (a : OfferFix J.U s) (fr : MemEqOutside (Twins.writes J) s t) :
    OfferFix J.U t := by
  have lo := v.low
  have hi := v.high
  have b := J.d.bounds
  have lim : 0x100000 ≤ MS_TAB_END := by decide
  have read (k : Nat) (h : k = 0 ∨ k = 8 ∨ k = 48 ∨ k = 56 ∨ k = 96 ∨ k = 104) :
      ub t k = ub s k := by
    apply fr
    rw [bv_ofNat_toNat_of_lt (by unfold UB; omega)]
    simp [Twins.writes,Job.writes,rootRange,Twins.ranges,Twins.cell,stateAddr,UB]; omega
  refine ⟨(read _ (by decide)).trans a.hd,(read _ (by decide)).trans a.tree,
    (read _ (by decide)).trans a.z6,(read _ (by decide)).trans a.z7,
    (read _ (by decide)).trans a.cr,(read _ (by decide)).trans a.m,a.addr,?_⟩
  apply ro_frame a.ro fr
  simp [Twins.writes,Job.writes,rootRange,Twins.ranges,Twins.cell,stateAddr,UB,RO_FOLD_ODD] at hi ⊢
  omega

theorem search_run_fixed {im : Image} {s : MachineState} {J : Job} (hc : At im 0x3560)
    (disp : CodeAt im 0x2c2c dispCode') (sel : Twins.Sel im) (pc : s.pc = 0x3010)
    (v : J.Valid) (lower : J.d.layer.val < 3) (hd : J.d = Setup.plan J.d.layer J.d.tree)
    (reg : s.getReg .x3 = W (addr J.d.layer)) (read : DataAt (Setup.book J.d.layer) (addr J.d.layer) s)
    (a : Parent s J.U) (ends : StagedEnds J.d s J.ends)
    (sp : s.getReg .x2 = W J.F) (tree : s.getReg .x12 = W J.d.tree) :
    SimRun im s (fullUP J.ctx J.judge (htShape J.d.layer) J.k)
      (8+Setup.cost J.d.layer.val+15 + (Twins.initCost J.d + Twins.budget J))
      fun t y c => OfferFix J.U t ∧ MemEqOutside (writes J) s t ∧ Twins.ResultAt J t y ∧
        c.blocks ≤ (htShape J.d.layer).lazyHard (fun _ => 1) J.k + mTop J.d.layer ∧
        c.cycles + 104565 ≤ SFit.lists J.d.layer + (130+104)*mTop J.d.layer + 14*13000 := by
  obtain ⟨al,lo,hi⟩ := addr_ok J.d.layer
  obtain ⟨u,ru,pu,gu,mu,rows,empty,x,y,num⟩ := Setup.prepare hc.init pc J.d.layer J.d.tree al lo hi reg read
  rw [← hd] at mu rows empty x y
  have parent : Parent u J.U := by
    refine ⟨(gu _ (by decide)).trans a.header,(gu _ (by decide)).trans a.tree,
      (gu _ (by decide)).trans a.carry,(gu _ (by decide)).trans a.metadata,a.addr,?_⟩
    apply ro_frame a.ro mu
    have := J.d.bounds
    simp [RO_FOLD_ODD]; omega
  have nn : u.getReg .x30 = W J.n := by rw [(v.caps lower).1]; exact num
  obtain ⟨w,rw',pw,mw,arg⟩ := input (J:=J) hc.call hc.rest pu (lower_ult ((gu _ (by decide)).trans sp) (by have := v.below; omega)) parent nn rows (Setup.staged ends mu)
    ((gu _ (by decide)).trans sp) ((gu _ (by decide)).trans tree) x y empty
  have run := Twins.clear_search sel hc.search ⟨hc.walk,loop_back_disp' hc.hop disp,hc.miss⟩ v lower pw arg
  refine SimRun.conseq (SimRun.steps_then (ru.trans rw') run) le_rfl ?_
  rintro t y c ⟨c',⟨mem,exit,blocks,cyc⟩,_,rfl⟩ _
  refine ⟨keep_offer v arg.fix mem,?_,exit,by simpa only [ExecCost.add,Nat.zero_add] using blocks,?_⟩
  · intro p out
    rw [mem p (fun r hr => out r (List.mem_cons_of_mem _ hr)),mw p (by
      intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      exact out _ (List.mem_cons_self ..)),mu p (by
      intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      exact out _ (by simp [writes,Twins.writes,Job.writes]))]
  · have := Setup.cost_bound J.d.layer.isLt
    simp only [ExecCost.add]; omega

theorem search_run {im : Image} {s : MachineState} {J : Job} (hc : At im 0x3560)
    (disp : CodeAt im 0x2c2c dispCode') (sel : Twins.Sel im) (pc : s.pc = 0x3010)
    (v : J.Valid) (lower : J.d.layer.val < 3) (hd : J.d = Setup.plan J.d.layer J.d.tree)
    (reg : s.getReg .x3 = W (addr J.d.layer)) (read : DataAt (Setup.book J.d.layer) (addr J.d.layer) s)
    (a : Parent s J.U) (ends : StagedEnds J.d s J.ends)
    (sp : s.getReg .x2 = W J.F) (tree : s.getReg .x12 = W J.d.tree) :
    SimRun im s (fullUP J.ctx J.judge (htShape J.d.layer) J.k)
      (8+Setup.cost J.d.layer.val+15 + (Twins.initCost J.d + Twins.budget J))
      fun t y c => MemEqOutside (writes J) s t ∧ Twins.ResultAt J t y ∧
        c.blocks ≤ (htShape J.d.layer).lazyHard (fun _ => 1) J.k + mTop J.d.layer ∧
        c.cycles + 104565 ≤ SFit.lists J.d.layer + (130+104)*mTop J.d.layer + 14*13000 := by
  exact (search_run_fixed hc disp sel pc v lower hd reg read a ends sp tree).conseq le_rfl
    (fun _ _ _ post _ => post.2)

/-- Yukon R-s: the top copy at 0x318c jumps to the shared `Setup.program` at 0x3010; the call's sp dispatch at
0x3090 sends the top search (sp ≥ 0xfa0000) to the bucket clear at 0x320c: 3 steps more than `top_entry`. -/
theorem top_entry_s {im : Image} {s : MachineState} {tree a : Nat} {ends : List (List Node)}
    (hc : At im 0x3560) (hp : s.pc = 0x318c) (sp : 0xfa0000 ≤ (s.getReg .x2).toNat)
    (al : a%8 = 0) (lo : 0x60000 ≤ a) (hi : a+(Setup.book 3).length ≤ MEMORY_BYTES)
    (reg : s.getReg .x3 = W a) (h : DataAt (Setup.book 3) a s)
    (word : s.getReg .x12 = W tree) (e : StagedEnds Setup.d3.top s ends) :
    ∃ v, Steps im s 1630432 1630432 v ∧ v.pc = 0x3238 ∧ Setup.Entered s v tree ends := by
  have jmp : CodeAt im 0x318c [0xe85ff06f#32] := CodeAt.sub hc.top 0 1 (by decide)
  have j1 : Steps im s 1 1 (s.setPC 0x3010#64) := by
    have q := jump jmp 0x1ffe84#21 rfl hp
    rwa [show ((0x318c : Word) + signExtend21 0x1ffe84#21) = 0x3010#64 by decide] at q
  have clear : CodeAt im 0x320c Packed.clearCode := CodeAt.sub hc.top 32 3 (by decide)
  have last : CodeAt im (0x320c+12) Setup.topCode := CodeAt.sub hc.top 35 8 (by decide)
  obtain ⟨u,ru,pu,gu,mu,rows,empty,x,y,_⟩ := Setup.prepare (s := s.setPC 0x3010#64) hc.init rfl 3 0 al lo hi
    (by rw [MachineState.getReg_setPC]; exact reg) (fun i hi => by rw [MachineState.getMem_setPC]; exact h i hi)
  obtain ⟨_,_,cost',_⟩ := Setup.top_bounds
  change Steps im (s.setPC 0x3010#64) (8+Setup.cost 3) (8+Setup.cost 3) u at ru
  rw [cost'] at ru
  have ru' : Steps im s 10851 10851 u := j1.trans ru
  have g2 : u.getReg .x2 = s.getReg .x2 := (gu _ (by decide)).trans MachineState.getReg_setPC
  have g12 : u.getReg .x12 = s.getReg .x12 := (gu _ (by decide)).trans MachineState.getReg_setPC
  obtain ⟨v,rv,pv,gv,mv⟩ := call_top hc.call pu (by rw [g2]; exact sp)
  obtain ⟨t,rt,pt,ent⟩ := Setup.top_entry_gen clear last word e
    ⟨u,ru',g2,g12,fun q hq => (mu q hq).trans MachineState.getMem_setPC,rows,empty,x,y,v,rv,pv,gv,mv⟩
  exact ⟨t,rt,pt.trans (by decide),ent⟩

theorem top_run {im : Image} {s : MachineState} {tree m n : Nat} {ends : List (List Node)}
    {l r : Tr} {done : MachineState → Option (VT × VT) → Prop}
    (hc : At im 0x3560) (disp : CodeAt im 0x2c2c dispCode') (hp : s.pc = 0x318c)
    (sp : 0xfa0000 ≤ (s.getReg .x2).toNat) (reg : s.getReg .x3 = W (addr 3))
    (h : DataAt (Setup.book 3) (addr 3) s)
    (word : s.getReg .x12 = W tree) (e : StagedEnds Setup.d3.top s ends)
    (shape : htShape 3 = .join m n l r)
    (exits : TopE.HandlersB (TopE.topBudget-4) im 0x3238 s tree ends m n l r done) :
    SimRun im s (searchP (htCtx 3 tree ends) (htShape 3) (htHeight 3)) (SFit.lists 3)
      fun t z c => done t z ∧ (∀ p, z = some p → FitPair (htShape 3) p) ∧
        c.blocks ≤ 111744 ∧ c.cycles ≤ SFit.lists 3 := by
  obtain ⟨al,lo,hi⟩ := addr_ok 3
  have bound : l.hardAt+r.hardAt = 111744 := by
    have := TopE.room3.1
    rw [shape] at this
    exact this
  exact TopE.top_sim TopE.room3.1 shape
    ((TopE.ms_core_gen hc.walk (loop_back_disp' hc.hop disp) (by omega)
      (top_entry_s hc hp sp al lo hi reg h word e) shape (by rw [bound]; decide) exits).mono
      (by unfold TopE.topBudget; omega) (fun _ _ _ _ _ res => res))

theorem loaded_image {resume batch : List (BitVec 32)} {main fail win : BitVec 32}
    {hole1 hole2 rest : List (BitVec 32)} {extra : List Byte} {s : MachineState}
    (he : extra.length ≤ 60640) (ha : extra.length%16 = 0)
    (h : DataAt (image resume batch main fail win hole1 hole2 rest extra).data
      (dataBase (image resume batch main fail win hole1 hole2 rest extra)) s) (l : Fin 4) :
    DataAt (Setup.book l) (addr l) s := by
  exact loaded (body := wotsBody offerPre (fallbackMid resume batch)
    (signPost (Retry.exits main 0x51c0006f) (Retry.body fail 0x1180106f (Guard.block
      (Left.driver 0x07c0006f 0x0880006f (Left.markCode (Twins.code ++
        Twins.start win (lowerFolds hole1 hole2 (savedFolds (bodyCode rest)))))))))) he ha h l

def parent (l : Fin 4) (tr lf cr : Nat) : Up :=
  ⟨l.val+1,tr,lf,cr,RO_META+128*(l.val+1)⟩

theorem parent_ok {l : Fin 4} {tr lf cr : Nat} (hl : l.val < 3)
    (le : lf < htN (l.val+1)) (carry : cr < htCarryT (l.val+1)) :
    UpOK (parent l tr lf cr) := by
  have hy : l.val+1 < 4 := by omega
  refine ⟨⟨Nat.zero_le _,hy⟩,?_,?_,?_⟩
  · exact lt_of_lt_of_le le ((by decide : ∀ i < 4, htN i ≤ 4096) _ hy)
  · exact lt_of_lt_of_le carry ((by decide : ∀ i < 4, htCarryT i ≤ 2^64) _ hy)
  · simp only [parent]; fin_cases l <;> decide

theorem split_shape (l : Fin 4) : ∃ m left right, htShape l = .join m (mTop l) left right := by
  fin_cases l <;> simp only [htShape,htHeight] <;> rw [shape,if_neg (by decide)] <;>
    exact ⟨_,_,_,rfl⟩

def price (l : Fin 4) := SFit.lists l + (130+104)*mTop l + 14*13000

def frame (d : WalkPlan) (F : Nat) :=
  (UB,UB+128) :: ([(0x1000,0x1060),(0x40000,d.rowEnd),(0x700000,d.limit)] ++
    rootRange F ++ Twins.ranges d)

private theorem fuel_bound {w x y z u p : Nat} (a : w + 130*x + y + 2000000 ≤ p)
      (b : z ≤ 1769479) (c : u ≤ 25933) : 8+u+15 + (z + (w + (y + 100000))) ≤ p := by
  calc
    _ ≤ 8+25933+15 + (1769479+(w+(y+100000))) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl c) le_rfl) (Nat.add_le_add b le_rfl)
    _ = w+y+(8+25933+15+1769479+100000) := by ac_rfl
    _ ≤ w + 130*x + y + 2000000 :=
      Nat.add_le_add (Nat.add_le_add (Nat.le_add_right _ _) le_rfl) (by decide)
    _ ≤ _ := a

theorem fuel {J : Job} (v : J.Valid) (hl : J.d.layer.val < 3) :
    8+Setup.cost J.d.layer.val+15 + (Twins.initCost J.d + Twins.budget J) ≤ price J.d.layer := by
  exact fuel_bound (v.room hl) (Twins.init_cost v.plan hl) (Setup.cost_bound J.d.layer.isLt)

theorem msU_run_fixed {im : Image} {s : MachineState} {l : Fin 4} {tree tr lf cr F : Nat}
    {ends : List (List Node)} (hc : At im 0x3560) (disp : CodeAt im 0x2c2c dispCode') (sel : Twins.Sel im) (pc : s.pc = 0x3010)
    (hl : l.val < 3) (le : lf < htN (l.val+1)) (carry : cr < htCarryT (l.val+1))
    (reg : s.getReg .x3 = W (addr l)) (read : DataAt (Setup.book l) (addr l) s)
    (a : Parent s (parent l tr lf cr)) (staged : StagedEnds (Setup.plan l tree) s ends)
    (sp : s.getReg .x2 = W F) (al : F%8 = 0) (lo : MS_TAB_END+48 ≤ F)
    (hi : F+144 ≤ RO_FOLD_ODD) (below : F+144 ≤ 0xfa0000) (grid : 0xf91000 ≤ F) (word : s.getReg .x12 = W tree) :
    SimRun im s (fullUP (upCtx (htCtx l tree ends) (htHeight l) (l.val+1) tr lf)
      (accU (skipOK (l.val+1)) (l.val+1) cr) (htShape l) (htHeight l)) (price l)
      fun t y c => OfferFix (parent l tr lf cr) t ∧ MemEqOutside (frame (Setup.plan l tree) F) s t ∧ t.getReg .x2 = s.getReg .x2 ∧
        c.blocks ≤ (htShape l).lazyHard (fun _ => 1) (htHeight l) + mTop l ∧
        c.cycles + 104565 ≤ price l ∧
        match y with
        | none => t.pc = outPC ∧ t.getReg .x10 = 0
        | some (p,ans) => t.pc = 0x26d0 ∧ t.getReg .x10 = 1 ∧ PairAt t 0x60000 (htShape l) p ∧
            WDigs t ((decodeHWotsTarget (l.val+1) cr ans).getD []) (htL (l.val+1)) := by
  obtain ⟨m,left,right,eq⟩ := split_shape l
  let J : Job := ⟨Setup.plan l tree,parent l tr lf cr,ends,F,m,mTop l,left,right⟩
  have v : J.Valid := ⟨Setup.plan_valid l tree,eq,parent_ok hl le carry,al,lo,hi,below,grid⟩
  have run := search_run_fixed (J := J) hc disp sel pc v hl rfl reg read a staged sp word
  refine SimRun.conseq run ?_ ?_
  · exact fuel v hl
  · rintro t y c ⟨fixed,mem,⟨stack,exit⟩,blocks,cyc⟩ _
    exact ⟨fixed,mem,stack.trans sp.symm,blocks,cyc,exit⟩


theorem msU_run {im : Image} {s : MachineState} {l : Fin 4} {tree tr lf cr F : Nat}
    {ends : List (List Node)} (hc : At im 0x3560) (disp : CodeAt im 0x2c2c dispCode') (sel : Twins.Sel im) (pc : s.pc = 0x3010)
    (hl : l.val < 3) (le : lf < htN (l.val+1)) (carry : cr < htCarryT (l.val+1))
    (reg : s.getReg .x3 = W (addr l)) (read : DataAt (Setup.book l) (addr l) s)
    (a : Parent s (parent l tr lf cr)) (staged : StagedEnds (Setup.plan l tree) s ends)
    (sp : s.getReg .x2 = W F) (al : F%8 = 0) (lo : MS_TAB_END+48 ≤ F)
    (hi : F+144 ≤ RO_FOLD_ODD) (below : F+144 ≤ 0xfa0000) (grid : 0xf91000 ≤ F) (word : s.getReg .x12 = W tree) :
    SimRun im s (fullUP (upCtx (htCtx l tree ends) (htHeight l) (l.val+1) tr lf)
      (accU (skipOK (l.val+1)) (l.val+1) cr) (htShape l) (htHeight l)) (price l)
      fun t y c => MemEqOutside (frame (Setup.plan l tree) F) s t ∧ t.getReg .x2 = s.getReg .x2 ∧
        c.blocks ≤ (htShape l).lazyHard (fun _ => 1) (htHeight l) + mTop l ∧
        c.cycles + 104565 ≤ price l ∧
        match y with
        | none => t.pc = outPC ∧ t.getReg .x10 = 0
        | some (p,ans) => t.pc = 0x26d0 ∧ t.getReg .x10 = 1 ∧ PairAt t 0x60000 (htShape l) p ∧
            WDigs t ((decodeHWotsTarget (l.val+1) cr ans).getD []) (htL (l.val+1)) := by
  exact (msU_run_fixed hc disp sel pc hl le carry reg read a staged sp al lo hi below grid word).conseq le_rfl
    (fun _ _ _ post _ => post.2)

open ShrincsGolfCandidate.S2795.Scheme (seqM)

namespace SFit2
/-- Layout E' / `#1` unified fold budgets (leaving `StrideRun.lean` 100% untouched). -/
def fresh : Nat → Nat
  | 0 => 19866 + 7982140 + 8190039 + 90014577 + 512 * 512
  | 1 => 42547 + 36580444 + 19048849 + 144847256 + 512 * 992
  | 2 => 19056 + 7345530 + 8154124 + 90014577 + 512 * 512
  | _ => 22431 + 10174664 + 7119941 + 65325941 + 512 * 412
def hit : Nat → Nat
  | 0 => 19866 + 7982140 + 8190422 + 191048 + 512
  | 1 => 42547 + 36580444 + 19049250 + 158814 + 512
  | 2 => 19056 + 7345530 + 8154507 + 191048 + 512
  | _ => 0
def layer (l : Nat) := max (fresh l + SFit.lists l) (hit l)
def once := layer 3 + 1000000 + 130 + 51
def attempt := layer 2 + layer 1 + layer 0 + SFit.few + SFit.offers * (130 + 104) + 4 * 14 * 13000 + 3000000
def envelope_slack : Nat := CYCLE_LIMIT - (once + 26 * attempt + SFit.fuel * SFit.trial)
theorem sg_sum {startup tries trials n m : Nat}
    (hs : startup ≤ once) (hn : n ≤ 26) (hm : m ≤ SFit.fuel)
    (ht : tries ≤ n * attempt) (hd : trials ≤ m * SFit.trial) :
    startup + tries + trials < CYCLE_LIMIT := by
  have ht' := ht.trans (Nat.mul_le_mul_right attempt hn)
  have hd' := hd.trans (Nat.mul_le_mul_right SFit.trial hm)
  have env : once + 26 * attempt + SFit.fuel * SFit.trial < CYCLE_LIMIT := by decide
  omega
end SFit2

def topLoopSteps : Nat := 15020738
def topLoopCycles : Nat := 65325938

private theorem unified_leaf_steps_3 : Fold91.Unified.unifiedLeafSteps 3 true = 36450 := by decide +kernel
private theorem unified_leaf_cycles_3 : Fold91.Unified.unifiedLeafCycles 3 true = 158550 := by decide +kernel

private theorem next_run_u {im : Image} {base : Word} {i : Nat} {s : MachineState}
    (hc : CodeAt im (base+172) Fold91.Trace.TopLoop.advance) (pc : s.pc = base+172)
    (idx : s.getReg .x19 = W i) (limit : s.getReg .x20 = W 412) (hi : i < 412) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = Fold91.Trace.TopLoop.resume base (i+1) ∧
      t.getReg .x19 = W (i+1) ∧ t.getReg .x9 = s.getReg .x9 + 72 ∧
      t.getReg .x21 = s.getReg .x21 + 528 ∧ RegsPreserved [.x9,.x19,.x21] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have step := symRun_reloc Fold91.Trace.TopLoop.nextStep rfl hc s pc trivial
  have inc : s.getReg .x19 + 1#64 = W (i+1) := by rw [idx]; dsimp [W]; exact (BitVec.ofNat_add i 1).symm
  refine ⟨_,step,?_,inc,rfl,rfl,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  have eq : W (i+1) = W 412 ↔ i+1 = 412 := by
    dsimp [W]
    rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by decide)]
  rw [SymState.toState_pc]
  simp only [Fold91.Trace.TopLoop.resume,Fold91.Trace.TopLoop.nextStep.res,E.eval,BinOp.eval,CmpOp.eval,inc,limit,bne_iff_ne,ne_eq,eq,ite_not]
  split
  · exact bv_reloc_off base 172 4112 188 rfl
  · exact bv_reloc_off base 172 4080 156 rfl

private theorem top_turn_u {im : Image} {base : Word} {co : List Nat} {i : Nat} {s : MachineState}
    (hf : SavedAt im) (hc : CodeAt im base Fold91.Trace.TopLoop.code) (hi : i < 412)
    (h : Fold91.Trace.TopLoop.State co base i s) :
    SimRun im s (Sparse.leafM i co) (4 + Fold91.Unified.unifiedLeafSteps 3 true + 4) fun t y k =>
      Fold91.Trace.TopLoop.ResultAt co base i s t y ∧
      k.steps ≤ 4 + Fold91.Unified.unifiedLeafSteps 3 true + 4 ∧
      k.cycles ≤ 4 + Fold91.Unified.unifiedLeafCycles 3 true + 4 ∧
      k.calls = (Fold91.Trace.Compact.price 3 (Fold91.Trace.first 3 i) (Fold91.row91 3).size).calls ∧
      k.blocks = k.calls := by
  obtain ⟨u,su,pu,ra,ru,mu,g,cur⟩ := Fold91.Trace.TopLoop.enter hc hi h
  have sp : Fold91.Space (Fold91.Trace.TopLoop.src i) (Fold91.Trace.TopLoop.dst i) := by
    unfold Fold91.Trace.TopLoop.src Fold91.Trace.TopLoop.dst; constructor <;> omega
  have run := Fold91.Unified.unified_traced_leaf_return (l := 3) (lf := i) (base := 0x29f4)
    hf.unified sp hi (by rw [pu]; rfl) g cur
  have link : CodeAt im (base+172) Fold91.Trace.TopLoop.advance := by
    have l := (Fold91.split_code (Fold91.split_code (Fold91.split_code (Fold91.split_code hc).2).2).2).1
    change CodeAt im (base+156+12+4) _ at l
    rw [BitVec.add_assoc,BitVec.add_assoc] at l
    exact l
  have step : SimRun im u (Sparse.leafM i co) (Fold91.Unified.unifiedLeafSteps 3 true + 4)
      fun t y k => Fold91.Trace.TopLoop.ResultAt co base i s t y ∧
        k.steps ≤ Fold91.Unified.unifiedLeafSteps 3 true + 4 ∧
        k.cycles ≤ Fold91.Unified.unifiedLeafCycles 3 true + 4 ∧
        k.calls = (Fold91.Trace.Compact.price 3 (Fold91.Trace.first 3 i) (Fold91.row91 3).size).calls ∧
        k.blocks = k.calls := by
    refine run.then_steps_var ?_
    rintro v y k ⟨pv,len,roots,b,m,r,hst,hcy,hca,hbl⟩ _
    have rv : RegsPreserved ([.x1,.x6,.x24] ++ Fold91.Trace.Compact.clob) s v :=
      ru.trans m.regs (by decide) (by decide)
    obtain ⟨t,vt,pt,it,dt,st,rt,mt⟩ := next_run_u link (pv.trans ra)
      ((rv _ (by decide)).trans h.x19) ((rv _ (by decide)).trans h.x20) hi
    have mem : MemEqOutside (Fold91.Trace.frame 3 (Fold91.Trace.TopLoop.dst i)) s t :=
      fun a ha => (mt a).trans ((m.mem a ha).trans (mu a))
    have reg : RegsPreserved ([.x9,.x19,.x21] ++ ([.x1,.x6,.x24] ++ Fold91.Trace.Compact.clob)) s t :=
      rv.trans rt (by decide) (by decide)
    have eq : Fold91.Trace.afterLeaf 3 i = (i+1)*946 := by change i*946+946 = _; omega
    have buf_keep : Fold91.Buffers 3 0 0 (fun _ _ => 0) t := by
      refine Fold91.Buffers.init (Fold91.table_keep_high b.ro fun a _ => mt a) ((mt _).trans b.treeWord)
        (fun j hj => (mt _).trans (b.zeros (by decide) j hj))
        (fun j hj => (mt _).trans (b.pairs j hj).treeWord) ?_
      intro j hj pad
      have low := (b.pairs j hj).snd (.inl pad)
      rw [S54F.Row.pair,if_pos pad] at low
      exact ⟨(mt _).trans low.1,(mt _).trans low.2⟩
    refine ⟨4,4,t,le_rfl,vt,⟨?_,reg _ (by decide),mem,⟨len,?_⟩,?_,?_⟩,?_,?_,?_,?_⟩
    · refine ⟨pt,(reg _ (by decide)).trans h.x8,(reg _ (by decide)).trans h.x18,it,
        (reg _ (by decide)).trans h.x20,(reg _ (by decide)).trans h.x5,?_,
        (reg _ (by decide)).trans h.x11,(reg _ (by decide)).trans h.x12,?_,
        (reg _ (by decide)).trans h.x22,(reg _ (by decide)).trans h.x23,
        (reg _ (by decide)).trans h.x25,(reg _ (by decide)).trans h.x26,
        (reg _ (by decide)).trans h.x27,?_,?_,buf_keep⟩
      · rw [dt,rv .x9 (by decide),h.x9]
        change W _ + W 72 = _
        dsimp [W]
        rw [bv_ofNat_add,show Fold91.Trace.TopLoop.dst i+72 = Fold91.Trace.TopLoop.dst (i+1) by unfold Fold91.Trace.TopLoop.dst; omega]
        rfl
      · rw [st,rv .x21 (by decide),h.x21]
        change W _ + W 528 = _
        dsimp [W]
        rw [bv_ofNat_add,show Fold91.Trace.TopLoop.src i+528 = Fold91.Trace.TopLoop.src (i+1) by unfold Fold91.Trace.TopLoop.src; omega]
        rfl
      · rw [← eq]
        simp only [Fold91.Trace.Cursor,rt .x14 (by decide),rt .x15 (by decide),rt .x31 (by decide)]
        exact m.cursor
      · apply h.input.keep
        intro a ha hb
        apply mem
        simp [Fold91.Trace.frame,Fold91.Trace.slab,Fold91.Trace.isTop,Fold91.genRange,Fold91.Trace.TopLoop.dst,Fold91.chRng]; omega
    · intro j hj
      exact Fold91.node_keep (by unfold Fold91.Trace.TopLoop.dst; omega) (roots j hj) (fun a _ _ => mt a)
    · intro a ha z p
      rw [← eq]
      simp only [Fold91.Trace.Point,show Fold91.Trace.isTop 3 = true by decide,if_true,Fold91.lowAt,Fold91.Trace.acc,mt,rt .x15 (by decide)]
      refine m.keep a ha z ?_
      change Fold91.Trace.Point 3 (i * 946) a u z
      simp only [Fold91.Trace.Point,show Fold91.Trace.isTop 3 = true by decide,if_true,Fold91.lowAt,Fold91.Trace.acc,mu,ru .x15 (by decide)]
      exact p
    · intro c hc j hj
      simp only [Fold91.Trace.Point,show Fold91.Trace.isTop 3 = true by decide,if_true,Fold91.lowAt,Fold91.Trace.acc,mt,rt .x15 (by decide)]
      exact r.top hc hj
    · simp only [ExecCost.add]; omega
    · simp only [ExecCost.add]; omega
    · simp only [ExecCost.add,hca,Nat.add_zero]
    · simp only [ExecCost.add,hbl,hca,Nat.add_zero]
  refine (SimRun.steps_then su step).conseq (by omega) ?_
  rintro t y k ⟨k',⟨out,hs,hc,hca,hbl⟩,_,rfl⟩ _
  exact ⟨out,by simp only [ExecCost.add]; omega,by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add,Nat.zero_add]; exact hca,
    by simp only [ExecCost.add,Nat.zero_add]; exact hbl⟩

private theorem top_call_run {im : Image} {base : Word} {s : MachineState} {r : Reg} {op : BitVec 32} {addr : Word}
    (hc : CodeAt im base [op]) (pc : s.pc = base)
    (decode : decodeInstruction op = some (.base (.JALR .x1 r 0)))
    (target : s.getReg r = addr) (aligned : addr &&& ~~~1#64 = addr) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = addr ∧ t.getReg .x1 &&& ~~~1#64 = base+4 ∧
      RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hf := (CodeAt.fetch_at hc 0 op rfl s (by simpa using pc)).trans decode
  have step : ordinaryStep s (.base (.JALR .x1 r 0)) = some ((s.setReg .x1 (s.pc+4)).setPC addr) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,signExtend12,target]
    exact congrArg _ aligned
  refine ⟨_,Steps.step hf step (Steps.refl _),rfl,?_,?_,fun _ => rfl⟩
  · change (s.pc+4) &&& ~~~1#64 = _
    rw [pc]
    apply bv_and_not_one_of_even
    have := hc.2.1
    rw [BitVec.toNat_add]
    change (base.toNat + 4) % 2^64 % 2 = 0
    omega
  · intro j hj
    cases j <;> first | rfl | contradiction

private theorem top_finish_u {im : Image} {base : Word} {co : List Nat} {s : MachineState}
    (hf : SavedAt im) (hc : CodeAt im base Fold91.Trace.TopLoop.code)
    (h : Fold91.Trace.TopLoop.State co base 412 s) :
    ∃ t, Steps im s 3 3 t ∧ Fold91.Trace.TopLoop.Finished base 412 0 s t [] := by
  have link : CodeAt im (base+188) [0x000900e7#32] := by
    have l := (Fold91.split_code (Fold91.split_code (Fold91.split_code (Fold91.split_code hc).2).2).2).2
    change CodeAt im (base+156+12+4+16) _ at l
    simp only [BitVec.add_assoc] at l
    exact l
  obtain ⟨u,su,pu,ra,ru,mu⟩ := top_call_run link h.pc rfl h.x18 rfl
  have cur : Fold91.Trace.Cursor 3 SFit.points u := by
    simp only [Fold91.Trace.Cursor,show Fold91.Trace.isTop 3 = true by decide,if_true,
      ru .x14 (by decide),ru .x15 (by decide),ru .x31 (by decide)]
    exact h.cur
  obtain ⟨v,uv,pv,rv,mv,keep,pad⟩ := Fold91.Trace.flush_run hf.flush pu cur
  have step := Steps.of_ret hf.done 0 rfl v (by simpa using (show v.pc = 0x300c from pv))
  refine ⟨_,(su.trans uv).trans step,?_,(rv .x2 (by decide)).trans (ru .x2 (by decide)),?_,?_,pad,rfl,by simp⟩
  · change v.getReg .x1 &&& ~~~1#64 = _
    rw [rv .x1 (by decide),ra,BitVec.add_assoc]; rfl
  · intro a ha
    refine (mv a ?_).trans (mu a)
    have := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    change a.toNat < 0x100000 ∨ 0x6fe5d0 ≤ a.toNat at this
    simp only [List.forall_mem_singleton]
    change a.toNat < 0x6fe5d0-8 ∨ 0x6fe5d0 ≤ a.toNat
    omega
  · intro a ha z p
    have cp := keep a ha z (by
      simp only [Fold91.Trace.Point,show Fold91.Trace.isTop 3 = true by decide,if_true,Fold91.lowAt,Fold91.Trace.acc,mu,ru .x15 (by decide)]
      exact p)
    exact ⟨cp.1,cp.2⟩

private theorem top_loop_u {im : Image} {base : Word} {co : List Nat} {i n : Nat} {s : MachineState}
    (hf : SavedAt im) (hc : CodeAt im base Fold91.Trace.TopLoop.code)
    (hi : i + n = 412) (h : Fold91.Trace.TopLoop.State co base i s) :
    SimRun im s (seqM (fun j => Sparse.leafM j co) n i) (n * (4 + Fold91.Unified.unifiedLeafSteps 3 true + 4) + 3)
      fun t ys k => Fold91.Trace.TopLoop.Finished base i n s t ys ∧
        k.steps ≤ n * (4 + Fold91.Unified.unifiedLeafSteps 3 true + 4) + 3 ∧
        k.cycles ≤ n * (4 + Fold91.Unified.unifiedLeafCycles 3 true + 4) + 3 ∧
        k.blocks ≤ n * 924 ∧ k.calls ≤ n * 924 := by
  induction n generalizing i s with
  | zero =>
    rw [Nat.add_zero] at hi; subst i
    obtain ⟨t,run,out⟩ := top_finish_u hf hc h
    exact (SimRun.of_steps_val [] run).conseq (by omega)
      (by rintro _ _ _ ⟨rfl,rfl,rfl⟩ _; exact ⟨out,by simp,by simp,by simp,by simp⟩)
  | succ n ih =>
    rw [seqM]
    have lt : i < 412 := by omega
    have hcalls : (Fold91.Trace.Compact.price 3 (Fold91.Trace.first 3 i) (Fold91.row91 3).size).calls = 924 := by
      simp [Fold91.Trace.Compact.price, Fold91.Trace.Compact.bodyPrice, ExecCost.add]
      decide +kernel
    refine ((top_turn_u hf hc lt h).bind
      (fun t y _ ht _ => Fold91.simMapBind (ih (i := i+1) (by omega) ht.1.state) (fun ys => y :: ys))).conseq
      (by rw [Nat.succ_mul]; omega) ?_
    rintro u _ k ⟨t,y,k1,k2,⟨head,hs1,hc1,hca1,hbl1⟩,_,⟨ys,⟨tail,hs2,hc2,hbl2,hca2⟩,rfl⟩,_,rfl⟩ _
    rw [hcalls] at hca1
    exact ⟨tail.cons lt head,
      by simp only [ExecCost.add]; rw [Nat.succ_mul]; omega,
      by simp only [ExecCost.add]; rw [Nat.succ_mul]; omega,
      by simp only [ExecCost.add]; rw [Nat.succ_mul]; omega,
      by simp only [ExecCost.add]; rw [Nat.succ_mul]; omega⟩

theorem topLoop_run_unified {im : Image} {base : Word} {co : List Nat} {s : MachineState}
    (hf : SavedAt im) (hc : CodeAt im base Fold91.Trace.TopLoop.code) (pc : s.pc = base)
    (start : Fold91.Trace.TopLoop.Starts co s) (ro : DataAt (paddedFoldTable (Fold91.row91 3)) (Fold91.tabBase 3) s) :
    SimRun im s (seqM (fun j => Sparse.leafM j co) (htN 3) 0) topLoopSteps fun t ys k =>
      t.pc = base+192 ∧ t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside (Fold91.Trace.TopLoop.rows 0) s t ∧
      Fold91.Trace.TopLoop.EndsAt t (ys.map Prod.fst) ∧ Fold91.Trace.TopLoop.CacheAt t (ys.map Prod.snd) ∧
      (∀ b ≥ 56, (t.getMem (W (SFit.cacheEnd-8))).getLsbD b = false) ∧
      k.steps ≤ topLoopSteps ∧ k.cycles ≤ topLoopCycles ∧ k.blocks ≤ 380688 := by
  obtain ⟨a,sa,ha,sp,m⟩ := Fold91.Trace.TopLoop.init_run (Fold91.split_code hc).1 pc start ro
  have hst : 39 + (htN 3 * (4 + Fold91.Unified.unifiedLeafSteps 3 true + 4) + 3) ≤ topLoopSteps := by
    rw [unified_leaf_steps_3]; change 39 + (412 * (4 + 36450 + 4) + 3) ≤ 15020738; omega
  have hcyb : 39 + (htN 3 * (4 + Fold91.Unified.unifiedLeafCycles 3 true + 4) + 3) ≤ topLoopCycles := by
    rw [unified_leaf_cycles_3]; change 39 + (412 * (4 + 158550 + 4) + 3) ≤ 65325938; omega
  refine (SimRun.steps_then sa (top_loop_u hf hc rfl ha)).conseq hst ?_
  rintro t ys k ⟨c,⟨h,hs,hcy,hbl,_⟩,_,rfl⟩ _
  exact ⟨h.pc,h.sp.trans sp,(m.mono (fun _ ha _ hr => ha _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))).trans h.mem,
    h.results.1,h.results.2,h.pad,
    by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add] at hbl ⊢; rw [Nat.zero_add]; have : htN 3 = 412 := rfl; rw [this] at hbl; omega⟩

shrincs_block topArgsBlock := symRun {} topArgs 0x3180#64 3

theorem top_args {im : Image} {s : MachineState} (hc : At im 0x3560) (pc : s.pc = 0x3180) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = 0x318c ∧ t.getReg .x3 = W (addr 3) ∧
      t.getReg .x12 = 0 ∧ t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_sound topArgsBlock hc.args s pc (by
    simp only [Result.obligs,topArgsBlock.res,Oblig.all]),rfl,rfl,rfl,rfl,fun _ => rfl⟩


theorem keep_book {s t : MachineState} (h : DataAt (Setup.book 3) (addr 3) s)
    (fr : MemEqOutside (Fold91.Trace.TopLoop.rows 0) s t) :
    DataAt (Setup.book 3) (addr 3) t := by
  intro i hi
  rw [fr, h i hi]
  have bound := (addr_ok 3).2.2
  rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at bound; omega)]
  change ∀ r ∈ [(0xd4000,0xdb3e0),(0x100000,0x6fe5d0),(0x1000,0x1060),(0x3600,0x38d0)],
    addr 3 + 8*i < r.1 ∨ r.2 ≤ addr 3 + 8*i
  have ha : addr 3 = 0xff3250 := rfl
  simp [ha]; omega

theorem cache_run {im : Image} {s : MachineState} {co : List Nat} (hc : At im 0x3560) (pc : s.pc = 0x30c0)
    (start : Fold91.Trace.TopLoop.Starts co s) (ro : Survive.RodataAt s)
    (read : DataAt (Setup.book 3) (addr 3) s) :
    SimRun im s (seqM (fun j => Sparse.leafM j co) (htN 3) 0) (topLoopSteps+3) fun t ys k =>
      t.pc = 0x318c ∧ t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x3 = W (addr 3) ∧
      t.getReg .x12 = 0 ∧ DataAt (Setup.book 3) (addr 3) t ∧
      MemEqOutside (Fold91.Trace.TopLoop.rows 0) s t ∧ StagedEnds Setup.d3.top t (ys.map Prod.fst) ∧
      Fold91.Trace.TopLoop.CacheAt t (ys.map Prod.snd) ∧
      (∀ b ≥ 56, (t.getMem (W (SFit.cacheEnd-8))).getLsbD b = false) ∧
      k.steps ≤ topLoopSteps+3 ∧ k.cycles ≤ topLoopCycles+3 ∧ k.blocks ≤ 380688 := by
  refine (topLoop_run_unified hc.folds hc.cache pc start (Fold91.loaded ro 3)).then_steps_var ?_
  rintro u ys k ⟨pu,sp,m,e,c,pad,hst,hcy,hbl⟩ _
  obtain ⟨t,run,pt,a,b,stack,mem⟩ := top_args hc pu
  have frame : MemEqOutside (Fold91.Trace.TopLoop.rows 0) s t :=
    fun p h => (mem p).trans (m p h)
  refine ⟨3,3,t,le_rfl,run,pt,stack.trans sp,a,b,keep_book read frame,frame,⟨?_,?_⟩,
    c.keep (fun p _ _ => mem p),?_,by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add]; omega,by simp only [ExecCost.add]; omega⟩
  · intro i hi
    exact (e.2 i hi).1
  · intro i hi j hj
    have root := (e.2 i hi).2 j hj
    simp only [NodeAt,mem]
    exact root
  · intro i hi
    rw [mem]; exact pad i hi

end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Lower

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2769.Scheme
open Survive Survive.Link Packed

set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open OracleComp ShrincsGolfCandidate.S2795.Machine.Specs

/-- The caller's return slot; Yukon R-e: both walk exits reach 0x3488 through the dispatchers. -/
def route (stop : BitVec 32) (rest : List (BitVec 32)) := stop :: rest

theorem routed {im : Image} {stop : BitVec 32} {rest : List (BitVec 32)}
    {sp : Word} (_hc : At im sp) (tail : CodeAt im 0x3484 (route stop rest)) :
    CodeAt im 0x3484 [stop] ∧ CodeAt im 0x3488 rest := by
  change CodeAt im 0x3484 ([stop] ++ rest) at tail
  exact Fold91.split_code tail

/-- Yukon R-e: the top search (sp = 0xfa0000) leaves the shared walk through D0/D8 and reaches 0x3488
in at most 6 steps; only x3, x24 and x25 change. -/
theorem top_route {im : Image} {sp : Word} (hc : At im sp) (disp : CodeAt im 0x2c2c dispCode')
    {s : MachineState} {tree : Nat}
    {ys : List (List Node)} {m n : Nat} {l r : Tr} (top : s.getReg .x2 = 0xfa0000#64) :
    ∀ {v u : MachineState} {h : HalfP}, Setup.Entered s v tree ys →
      Top.LazyReady 0x3238 Setup.d3 ys m n l r v u h →
      ∃ a k, Steps im u k k a ∧ k ≤ 6 ∧ TopE.Routed 0x3488 u a h := by
  intro v u h entered ready
  have link := hc.search.retry
  have sh : Shared im := ⟨hc.walk,loop_back_disp' hc.hop disp,hc.miss⟩
  have sp : u.getReg .x2 = 0xfa0000#64 := ready.stack.trans (entered.sp.trans top)
  have exit := ready.exit
  cases eq : h.q with
  | nil =>
    rw [eq] at exit
    obtain ⟨a,run,pa,x,y,g,mm⟩ := Retry.miss_top' link sh exit sp
    exact ⟨a,6,run,le_rfl,⟨pa,fun r hr => g r (fun h => hr (List.mem_cons_of_mem _ h)),mm,
      by rw [eq]; exact ⟨x,y⟩⟩⟩
  | cons p q =>
    rw [eq] at exit
    obtain ⟨a,run,pa,g,mm⟩ := Retry.accept_top' link sh exit.1 sp
    refine ⟨a,4,run,by decide,⟨pa,fun r hr => g r (fun h => hr (by simp at h; simp [h])),mm,?_⟩⟩
    rw [eq]
    exact ⟨(g _ (by decide)).trans exit.2.1,(g _ (by decide)).trans exit.2.2⟩

def searchFrame := [(0x1000,0x1060),(0x40000,0x100000),(0x700000,0xfa0000)]

def Driver (im : Image) (sp : Word) : Prop :=
  ∀ (u : MachineState) (ys : List (List Node)) (m n : Nat) (l r : Tr),
    htShape 3 = .join m n l r → u.getReg .x2 = sp →
    TopE.Continuation im 0x3238 0x3488 u 0 ys m n l r
      (fun t z => TopE.Picked 0x3484 sp t z ∧ MemEqOutside searchFrame u t)

def Scatter (im : Image) (s : MachineState) (seed : BitVec 128) (steps : Nat) :=
  SimRun im s (coefsM seed 3 0) steps fun a co c =>
    a.pc = 0x30c0 ∧ a.getReg .x2 = s.getReg .x2 ∧ MemEqOutside (SFit.treeFrame 3 false) s a ∧
    Fold91.Trace.TopLoop.Starts co a ∧ Survive.RodataAt a ∧ DataAt (Setup.book 3) (addr 3) a ∧
    c.cycles + (topLoopCycles + 3) ≤ SFit2.fresh 3 ∧ c.blocks ≤ 166

theorem leaves_run {im : Image} {s : MachineState} {seed : BitVec 128} {steps : Nat}
    (hc : At im 0x3560) (pre : Scatter im s seed steps) :
    SimRun im s (Sparse.leavesM seed) (steps+(topLoopSteps+3)) fun t ys k =>
      t.pc = 0x318c ∧ t.getReg .x3 = W (addr 3) ∧ t.getReg .x12 = 0 ∧
      DataAt (Setup.book 3) (addr 3) t ∧ StagedEnds Setup.d3.top t (ys.map Prod.fst) ∧
      Fold91.Trace.TopLoop.CacheAt t (ys.map Prod.snd) ∧
      t.getReg .x2 = s.getReg .x2 ∧ k.cycles ≤ SFit2.fresh 3 ∧
      MemEqOutside (SFit.treeFrame 3 false) s t ∧ k.blocks ≤ 380854 := by
  unfold Sparse.leavesM
  refine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.SimRun.bind_flat pre ?_
  rintro a co c ⟨pc,sp,fr,st,ro,read,cap,b⟩ _
  refine (cache_run hc pc st ro read).conseq le_rfl ?_
  rintro t ys k ⟨p,stack,x,y,h,m,e,save,_,_,hcy,hbl⟩ _
  refine ⟨p,x,y,h,e,save,stack.trans sp,by simp only [ExecCost.add]; omega,fr.trans (m.mono ?_),Nat.add_le_add b hbl⟩
  intro z hz
  simp [Fold91.Trace.TopLoop.rows,Fold91.Trace.TopLoop.dst,Fold91.Trace.slab,
    Fold91.Trace.isTop,Fold91.chRng,SFit.treeFrame] at hz ⊢
  omega

theorem tree_run {im : Image} {s : MachineState} {seed : BitVec 128} {steps : Nat}
    {stop : BitVec 32} {rest : List (BitVec 32)}
    (hc : At im 0x3560) (disp : CodeAt im 0x2c2c dispCode') (tail : CodeAt im 0x3484 (route stop rest))
    (top : s.getReg .x2 = 0xfa0000#64)
    (pre : Scatter im s seed steps) (driver : Driver im (s.getReg .x2)) :
    SimRun im s (Sparse.treeM searchP seed) (steps+(topLoopSteps+3)+SFit.lists 3) fun t z c =>
      TopE.Picked 0x3484 (s.getReg .x2) t z.1.top ∧
      (∀ p, z.1.top = some p → FitPair (htShape 3) p) ∧ Fold91.Trace.TopLoop.CacheAt t z.2 ∧
      MemEqOutside (SFit.treeFrame 3 false ++ searchFrame) s t ∧
      c.blocks ≤ 492598 ∧ c.cycles ≤ SFit2.layer 3 := by
  unfold Sparse.treeM
  refine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.SimRun.bind_flat (leaves_run hc pre) ?_
  rintro u ys k ⟨pc,x,y,h,e,save,stack,cap,fr,blocks⟩ _
  obtain ⟨m,l,r,shape⟩ := split_shape 3
  have exits := (driver u (ys.map Prod.fst) m _ l r shape stack).handlersB
    (top_route hc disp (stack.trans top)) shape
  have run := (top_run hc disp pc (by rw [stack,top]; decide) x h y e shape exits).map
    (fun p => (TreeOut.mk p,ys.map Prod.snd))
  rw [map_eq_bind_pure_comp] at run
  refine run.conseq le_rfl ?_
  rintro t z c ⟨p,⟨⟨picked,mem⟩,fit,count,cyc⟩,rfl⟩ _
  refine ⟨picked,fit,save.keep ?_,?_,Nat.add_le_add blocks count,
    (Nat.add_le_add cap cyc).trans (le_max_left _ _)⟩
  · intro a lo hi
    apply mem
    change a.toNat < 0x6fe5d0 at hi
    simp [searchFrame]; omega
  · intro a out
    rw [mem a (fun r hr => out r (List.mem_append_right _ hr))]
    exact fr a (fun r hr => out r (List.mem_append_left _ hr))

end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Lower
