import ShrincsGolfCandidate.Wct5.Machine.BipVerifyOuterCore
import ShrincsGolfCandidate.Wct5.Machine.BipVerifyFront
import ShrincsGolfCandidate.Wct5.Machine.BipVerifyAges
import ShrincsGolfCandidate.Wct5.Machine.BipVerifyLoop
import ShrincsGolfCandidate.Wct5.Machine.BipVerifyFormat

namespace ShrincsGolfCandidate.Wct5.Machine.BipVerifyAdapter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv Images Helpers BipVerifyBlocks BipVerifyFront BipVerifyFormat BipVerifyAges
set_option maxRecDepth 14000
set_option maxHeartbeats 800000

/-- The public decoder executes ordinary RV64 instructions only, including both failure exits. -/
theorem run : BipVerifyOuterCore.Entry BipWire.expand := by
  intro sig s hpc hbytes
  obtain ⟨hp,hq,hr⟩ := BipVerifyFields.sourceWords s sig hbytes
  have hrank := rankWord_eq s sig hr
  have hfront := front_run s hpc
  have hpcf := front_pc s sig hrank
  let rank := (BipWire.short sig).rank.toNat
  by_cases valid : rank < 534017484
  · rw [if_pos valid] at hpcf
    obtain ⟨loaded,pc0,hs21,hs22,hs20,hs23⟩ := startup_spec s sig hrank
    have start : Steps verifyImage s 13 13 (startup s) :=
      hfront.trans (initSteps (front s) hpcf)
    obtain ⟨u,n,c,path,hn,hc,hpu,hbars,hregs,hmem⟩ :=
      BipVerifyLoop.loop_spec (startup s) rank pc0 valid hs21 hs22 hs20 hs23
    have steps : Steps verifyImage s (13+n+13) (13+c+13) (gapsState u) :=
      (start.trans path).trans (gapsSteps u hpu)
    have gapEq : gapWord (u.getReg .x20) = agesWord rank := by rw [hbars]; rfl
    have hpcg := gaps_pc u
    rw [gapEq] at hpcg
    change (gapsState u).pc = (if agesWord rank &&& 0x8080808080#64=0#64 then 0x1a1c#64 else 0x1b3c#64) at hpcg
    have hg : (gapsState u).getReg .x20 = agesWord rank := (gaps_g u).trans gapEq
    obtain ⟨mask,lanes⟩ := ages_spec sig valid
    cases he : BipWire.expand sig with
    | none =>
      have miss : ¬(agesWord rank &&& 0x8080808080#64=0#64) := by
        intro h; have h' := mask.mp h; simp [he] at h'
      rw [if_neg miss] at hpcg
      exact ⟨rejectState _,_,_,steps.trans (rejectSteps _ hpcg),by change 13+n+13+2≤20000; omega,
        by change 13+c+13+2≤20000; omega,Or.inl ⟨rfl,reject_result _⟩⟩
    | some old =>
      have ok : agesWord rank &&& 0x8080808080#64=0#64 := mask.mpr (by simp [he])
      rw [if_pos ok] at hpcg
      have regs := gaps_regs u
      have base : (gapsState u).getReg .x27=4096#64 :=
        (regs .x27 (by decide)).trans ((hregs .x27 (by decide)).trans loaded.base)
      have mem (a : Word) : (gapsState u).getMem a=s.getMem a :=
        (gaps_mem u a).trans ((hmem a).trans (loaded.mem a))
      have sp : (gapsState u).getReg .x2=s.getReg .x2 :=
        (regs .x2 (by decide)).trans ((hregs .x2 (by decide)).trans loaded.sp)
      have p : (gapsState u).getReg .x8=s.getMem 0xd98#64 :=
        (regs .x8 (by decide)).trans ((hregs .x8 (by decide)).trans loaded.p)
      have q : (gapsState u).getReg .x9=s.getMem 0xda0#64 :=
        (regs .x9 (by decide)).trans ((hregs .x9 (by decide)).trans loaded.q)
      have r : (gapsState u).getReg .x18=s.getMem 0xda8#64 :=
        (regs .x18 (by decide)).trans ((hregs .x18 (by decide)).trans loaded.r)
      refine ⟨writeState _,_,_,steps.trans (writeSteps _ hpcg base),?_,?_,
        Or.inr ⟨old,rfl,write_pc _,write_x5 _,(write_sp _).trans sp,?_,?_⟩⟩
      · change 13+n+13+72≤20000; omega
      · change 13+c+13+72≤20000; omega
      · intro a ha
        rw [write_before _ base]
        · exact mem _
        · change a%2^64<3480; omega
      · apply write_bytes _ sig old he base
        · intro i hi
          rw [← hbytes i (by omega)]
          unfold MachineState.getByte
          rw [mem]
          rfl
        · exact p.trans hp
        · exact q.trans hq
        · rw [r]; exact hr
        · rw [hg]; exact lanes
  · rw [if_neg valid] at hpcf
    exact ⟨rejectState _,_,_,hfront.trans (rejectSteps _ hpcf),by decide,by decide,
      Or.inl ⟨rank_bad sig valid,reject_result _⟩⟩

end ShrincsGolfCandidate.Wct5.Machine.BipVerifyAdapter
