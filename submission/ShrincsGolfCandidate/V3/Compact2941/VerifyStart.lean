import ShrincsGolfCandidate.V3.Compact2941.VerifyReady
import ShrincsGolfCandidate.V3.Compact2941.VerifyGroups
import ShrincsGolfCandidate.V3.Compact2941.RetryMachine

namespace ShrincsGolfCandidate.V3.Compact2941.VerifierPrelude
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon Spec Requests Wire VerifyInput
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
private abbrev image := Images.verifyImage

private theorem nonce_words (w : Short) :
    (ShortModel.signature w).rand=(w.extractLsb' 0 64,w.extractLsb' 64 64) :=
  Prod.ext (ShortModel.low w 0 64 (by decide)) (ShortModel.low w 64 64 (by decide))

private theorem hmsgHeader (ctr : BitVec 25) :
    (W ctr.toNat <<< 8) ||| 3 = w0HMsg ctr.toNat := by
  have sm := ctr.isLt
  rw [BitVec.or_comm]
  change W 3 ||| (W ctr.toNat <<< 8)=_
  rw [word_or_shift _ _ _ (by decide) (by omega)]
  unfold w0HMsg;rw [Nat.mod_eq_of_lt sm,Nat.mul_comm ctr.toNat]

private theorem packetAt (m : Message) (pk : PublicKey) (w : Short) (s : MachineState)
    (counter : s.getMem 0x2400 = W (ShortModel.signature w).ctrFts.toNat)
    (low : ∀ a : Word,a.toNat<0x2000 → s.getMem a=(loaded m pk w).getMem a) :
    hashInput (request.res.toState s) =
      reqHMsg (ShortModel.signature w).ctrFts.toNat (ShortModel.signature w).rand m := by
  have formed : hashInput (request.res.toState s) =
      qBlock1 ((s.getMem 0x2400 <<< 8) ||| 3) 0 (s.getMem 0x80) (s.getMem 0x88)
        (s.getMem 0x30) (s.getMem 0x38) (s.getMem 0x40) (s.getMem 0x48) := by
    rw [hashInput_block1 _ rfl rfl];rfl
  rw [formed,counter,hmsgHeader,nonce_words]
  apply qBlock1_congr rfl rfl
  · exact (low _ (by decide)).trans (signature_word m pk w 0 (by decide) (by decide))
  · exact (low _ (by decide)).trans (signature_word m pk w 8 (by decide) (by decide))
  · exact (low _ (by decide)).trans (message_word m pk w 0)
  · exact (low _ (by decide)).trans (message_word m pk w 1)
  · exact (low _ (by decide)).trans (message_word m pk w 2)
  · exact (low _ (by decide)).trans (message_word m pk w 3)

private theorem expandedStart (m : Message) (pk : PublicKey) (w : Short) :
    ∃ k cy t, k≤2300 ∧ cy≤4200 ∧ Steps image (Selective2940Loader.afterLui (loaded m pk w)) k cy t ∧
      (if usable (compactView w) then Ready m pk w t else t.pc=0x1f60) := by
  obtain ⟨q,rfl⟩:=compactView.symm.surjective w
  simp only [Equiv.apply_symm_apply]
  let w:=compactView.symm q
  let s:=loaded m pk w
  let p:=unpack.res.toState s
  let g:=rangeRank.res.toState p
  have part := prefix_steps s (loaded_pc m pk w)
  have gr := init_guard p (prefix_pc s)
  have hb : unpack.res.steps≤120 ∧ unpack.res.cycles≤250 := by decide
  obtain ⟨fields,rg⟩:=parsed m pk q
  have sm : rank q < 2^64 := by unfold rank;have b:=q.counters.mixed.isLt;omega
  have rbranch : g.pc = (if Counters.valid q.counters then 0x20d4 else 0x2270) := by
    change (if !BitVec.ult (p.getReg .x10) (p.getReg .x11) then (0x2270 : Word) else 0x20d4)=_
    have limit : p.getReg .x11=424270 := rfl
    rw [rg,limit];change (if !decide ((W (rank q)).toNat<424270) then (0x2270 : Word) else 0x20d4)=_
    rw [show (W (rank q)).toNat=rank q from Nat.mod_eq_of_lt sm]
    by_cases ok : Counters.valid q.counters
    · have good : rank q < 424270 := ok
      simp only [good,decide_true,Bool.not_true,Bool.false_eq_true,if_false,if_pos ok]
    · have no : ¬ rank q < 424270 := ok
      simp only [no,decide_false,Bool.not_false,if_true,if_neg ok]
  by_cases valid : Counters.valid q.counters
  · let r:=setRank.res.toState g
    have seed : Steps image g 1 1 r := path_steps setRank trivial (init_entry g (rbranch.trans (if_pos valid)))
    have rankR : r.getReg .x27 = W (rank q) := rg
    obtain ⟨kg,cg,z,kgB,cgB,path,pc,d,c,b,a,mem,regs⟩ :=
      VerifyGridRoute.route (rank q) valid r rfl rankR
    have x21 : z.getReg .x21 = 0x2600 := (regs _ (by decide)).trans (scratch s)
    have gp : z.getReg .x3=0x2200 := (regs _ (by decide)).trans (starts s).2
    have t6 : z.getReg .x31=0x2000 := (regs _ (by decide)).trans (starts s).1
    have keep0 (addr : Word) : z.getMem addr=p.getMem addr := mem addr
    have pz : Parsed z q := fields.move keep0
    have hz : HighRegs z (Colex.decode (rank q)) := ⟨d,c,b,a⟩
    let u:=gridFinish.res.toState z
    let g2:=gridGuard.res.toState u
    have finish := grid_steps z pc x21 gp
    have finalGuard := finish_guard u rfl
    have whole := ((((part.trans gr).trans seed).trans path).trans finish).trans finalGuard
    have costs : gridFinish.res.steps≤100 ∧ gridFinish.res.cycles≤220 := by decide
    have branch : g2.pc = (if inRange (Counters.decode q.counters) then 0x2264 else 0x2270) := by
      change (if u.getReg .x22 != 0 then (0x2270 : Word) else 0x2264)=_
      by_cases good : inRange (Counters.decode q.counters)
      · have zero := (range_flag z q pz hz valid).mpr good
        change u.getReg .x22=0 at zero
        simp [zero,good]
      · have ne := mt (range_flag z q pz hz valid).mp good
        change u.getReg .x22 ≠ 0 at ne
        have noZero : u.getReg .x22 ≠ 0#64 := ne
        simp [ne,noZero,good]
    by_cases good : inRange (Counters.decode q.counters)
    · have usableQ : usable q := ⟨valid,good⟩
      simp only [if_pos usableQ]
      have g2src : g2.getReg .x31=0x2000 := t6
      have g2dst : g2.getReg .x3=0x2200 := rfl
      let call:=request.res.toState g2
      have req : Steps image g2 request.res.steps request.res.cycles call :=
        path_steps request trivial (hashBases_entry g2 _ (branch.trans (if_pos good)) g2src g2dst)
      have rcost : request.res.steps≤50 ∧ request.res.cycles≤55 := by decide
      have fix := grid_fixed z q pz
      have lo (x : Word) (hx : x.toNat<0x2000) : g2.getMem x=s.getMem x :=
        (grid_low z x hx).trans ((keep0 x).trans (initial_frame s x hx))
      have room : usable (compactView w) := by simpa only [w,Equiv.apply_symm_apply] using usableQ
      have gmem (a : Word) : g2.getMem a = (gridFinish.res.toState z).getMem a := rfl
      have callMem (a : Word) (large : 0x2040≤a.toNat) :
          call.getMem a=(gridFinish.res.toState z).getMem a :=
        (result_frame_outside_constants request.res g2 0x2000 0x2040 a (Or.inr large) (by decide)).trans (gmem a)
      have cf : g2.getMem 0x2400=W (ShortModel.signature w).ctrFts.toNat := by
        rw [ShortModel.groupF]
        simpa only [w,Equiv.apply_symm_apply] using (gmem 0x2400).trans fix.1
      refine ⟨_,_,call,by omega,by omega,whole.trans req,?_,packetAt m pk w g2 cf lo,?_,?_,?_,?_⟩
      · constructor <;> rfl
      · intro x hx
        have eq := result_frame_outside_constants request.res g2 0x2000 0x2040 x (Or.inl hx) (by decide)
        exact eq.trans (lo x hx)
      · simpa only [w,Equiv.apply_symm_apply] using (callMem 0x2408 (by decide)).trans fix.2.1
      · intro l
        have addr : 0x2040≤(W (0x2410+8*l.val)).toNat := by fin_cases l <;> decide
        simpa only [w,Equiv.apply_symm_apply] using (callMem _ addr).trans (fix.2.2 l)
      · intro l
        rw [ShortModel.groupLayer w room]
        have addr : 0x2040≤(W (0x23e0+8*l.val)).toNat := by fin_cases l <;> decide
        simpa only [w,Equiv.apply_symm_apply] using (callMem _ addr).trans (saved_counter z q pz hz l)
    · have invalid : ¬usable q := fun ok => good ok.2
      obtain ⟨t,tpath,tpc⟩ := stopBad g2 (branch.trans (if_neg good))
      exact ⟨_,_,t,by omega,by omega,whole.trans tpath,by simpa only [if_neg invalid] using tpc⟩
  · have invalid : ¬usable q := fun ok => valid ok.1
    obtain ⟨t,tpath,tpc⟩:=stopBad g (rbranch.trans (if_neg valid))
    exact ⟨_,_,t,by omega,by omega,(part.trans gr).trans tpath,by simpa only [if_neg invalid] using tpc⟩

theorem wireStart : Engine := by
  intro m pk b w
  have head := Selective2940Loader.run m pk b
  obtain ⟨k,c,t,hk,hc,tail,result⟩:=expandedStart m pk w
  exact ⟨_,_,t,by omega,by omega,head.trans tail,result⟩

end ShrincsGolfCandidate.V3.Compact2941.VerifierPrelude
