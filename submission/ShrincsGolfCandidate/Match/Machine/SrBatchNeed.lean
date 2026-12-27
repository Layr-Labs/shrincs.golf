import ShrincsGolfCandidate.ProofArchive
import ShrincsGolfCandidate.Match.SignerSearch
import ShrincsGolfCandidate.Match.SearchUP
import ShrincsGolfCandidate.Match.Machine.SrTwins
import ShrincsGolfCandidate.Match.Machine.ImgKeygen
import ShrincsGolfCandidate.Match.Machine.SrChain
import ShrincsGolfCandidate.S2795.Machine.Base
set_option debug.skipKernelTC true
section E1SrBatch
namespace ShrincsGolfCandidate.S2769.Machine.Sr
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
proof_archive 14254 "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"
end ShrincsGolfCandidate.S2769.Machine.Sr
end E1SrBatch
section E1SrBatchBlk
namespace ShrincsGolfCandidate.S2769.Machine.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 8000
proof_archive 994 "lZPLSsNAFIb3fYof3ExQQmxERHDhbSGICgVdiMgkOe0M5lJmplop3QrufAM3LvS1+iSeSRslVcSuMpeT73xz5oxMEkP3SCyERoldnEkX8OdUWwdxoN0lpYi7vLQHcXh+dHxb2FtL0qQqzEw1hA5CJ+8IZUcuUNKl6rDKCGLohwxrY5Yolhw2o03UwR3rzCh1I0M48PN9ltCFHBBTTvw3gEh4fFWZLPg9AS68Fo0dlZlFz/SUNJRhTknwoMhQB5hn53CvymmaffHtX9ODjlNUGSoYte/CeheTltMUk8ZpCuGZPrQheqXmLE2SaBxFUT/Z6cZrcZdrwj6z13cVuqrx3YCvjFecvX60FHp6UK6g4cP/VolpK4qj7f5qKrVBb5T8JTH5cT9TxoPl0n8UPmi1pFA5DzXWeWn2/LbcRTmVA8eXNcd7HfEDuNSw2PNtX6fg0SNMP+cC1YSWmpAZ62nfeXV4MI/nQPOA69nTCxTd8IzGMnWLX0PLleFTerpgttXFUKIq80dcf2lt1K9soc4HcTcYWV0OoPLg6zUVqzzMQpq75Wf5CQ=="
shrincs_block ms2F := symRun {} (bs 132 4) 0x1000#64 9
shrincs_block ms2Z := symRun {} (bs 175 3) 0x1000#64 9
shrincs_block ms2T := symRun {} (bs 284 3) 0x1000#64 9
shrincs_block ms2H := symRun {} (bs 188 1) 0x1000#64 9
shrincs_block ms2H1 := symRun {} (bs 189 11) 0x1000#64 11
shrincs_block ms2M := symRun {} (bm 9 1) 0x1000#64 9
shrincs_block ms2M1 := symRun { noAlias := true } (bm 10 17) 0x1000#64 17
variable {image : Image} {b : Word} {patch : BitVec 32}
proof_archive 3626 "1VbbbtpAEH3vV4xUNTIKsrgY41xIlVSJ8tAkFaBWIoqstb1gCxsTe7n1qVJf8hd5bPtb+ZLOLIYY4lwgRFUjES/jPTNnZ8/ZRbg8jHgA/gkorg278Cl0+KEAL2AdDhYoFhO2S0Ho0yiXAyXGaWfMdr0ebwgmOIbcPmFjFR81YA4Ci+USxTF60UWI2uGizjugjiuYYvcd4N/dzU8QeWiI/rycBorXXphe0mEbiu91LaeK8JwJ2F98XZnFhct7VBW4H3Mc6Dm4xGp5meMKYhBY8JcsDCBSfJBxmh6WM7Bc9mRkszB7zi41/e7mB7D8FHWGrWUIwUWx5TqS8GIuST2+B+7WwJpg2oi3sdlwd/vbzNP/eBLUBz0z4n5oQxCXTiBq+8leNQYW4E5SJ7Cb1gQcbnsOx67HQNtEodgL+hD2/Alc1nk88IUaWr7XifMymRpxHF1QRGW+Pxu6oe9g/NBxIpUPGcaPk+eRJ75yW2WOY37nUXi1B3zMbAFuLg8fkXFjEkihYOJO/AWz82jIHck5BvPu9k9etk7BACKSR3vQo54dwCLfeS4Ryqc5bVaaecCDY8nrBVSxOPV3lJG4b+NCnFTp+wrTbPN19u3mtK2RaefksvDzTsys1dq0taqVbGvpT1mr/MBaeiL1bGctGataSYxVNaSxnrLUkkn0h5Z6mUf0ae0CYde1RivDGriW8lrWaP1ja6zhidabe6K1jieaG/ZEydDWuG4yPPGIGZasInVZMqpTWcridNm86ppZ6d54lSeaDz2BS1jTE83/zxPNN/dE8xFPnDzlidNN3xOG8YT2i1L78aJCpaym4i4UkgPf2EFxz5WdKdM1NHiacS4bBrHK1qCIvKHH/BdL5H4KbfO1GbbNnuenZqyynacrHHHMsiI+BNc/BGWEO/ItjJxc8qTuYHB/fx803JuDgwPQKjNEMEIEK8M4A4ThbVCUMf3aNDRNr2paoVquFnYqlaJerNDJJLMWccKzkyhXUcevs8qR9xjXhCz9lpdkjSTDXLR8iNAxTFLgI6930SfnyG4BvaxJUhNKmVY8H54/Au4tgbe2trLgnwk+AytdHOLhTF6gYRfPcFryLGns+7OkSmLvsE2HOUq+m5NlaG3duYRjNxwlQcWEDzJZDcw9qRtraEq0KS8EkpcvpBrCgHcYyhSjahA6Jr9OXrrdqxT1+krUo2ep0/Y8oE7BTVH/Cw=="
macro "sr_ev" b:ident : tactic => `(tactic| simp only [Result.obligs, SymState.toState_getMem, $b:ident, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN,
  evL _ 48 (by decide), evL _ 32 (by decide), evL _ 3 (by decide), evL _ 1 (by decide), evR _ 45 (by decide), evR _ 48 (by decide), hlA, riA, mwA, BitVec.add_zero])
theorem lH1 (hc : CodeAt image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 189) {w e : Word} (hw : s.getMem (s.getReg .x6 + 18446744073709551608#64) = w)
    (he : s.getReg .x31 + hlA w = e) (h1 : Ok (s.getReg .x6 + 18446744073709551608#64)) (h2 : Ok e) (h3 : Ok (s.getReg .x30 + 18446744073709551608#64)) :
    ∃ t, Stp image b 11 188 [.x5, .x6, .x7, .x28, .x29, .x30] s t ∧
      t.getReg .x5 = s.getReg .x5 + 18446744073709551615#64 ∧
      t.getReg .x6 = s.getReg .x6 + 18446744073709551592#64 ∧
      t.getReg .x30 = s.getReg .x30 + 18446744073709551608#64 ∧
      ∀ a, t.getMem a = if a = e then s.getReg .x5 else if a = s.getReg .x30 + 18446744073709551608#64 then s.getMem e else s.getMem a := by
  subst hw; subst he
  refine ⟨_, ⟨symRun_reloc ms2H1 rfl (batchSub hc 189 11 (by decide)) s hpc (by
      sr_ev ms2H1.res; exact ⟨h3, h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), fun a => by sr_ev ms2H1.res⟩
  rw [SymState.toState_pc]; dsimp only [ms2H1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
theorem lM (hc : CodeAt image b CODE_ms_mark) (s : MachineState) (hpc : s.pc = ad b 9) :
    ∃ t, Stp image b 1 (if s.getReg .x5 = 0#64 then 27 else 10) [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc ms2M rfl (CodeAt.sub hc 9 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [ms2M.res, E.eval]; exact pcT (by sr_c) rfl rfl
theorem lM1 (hc : CodeAt image b CODE_ms_mark) (s : MachineState) (hpc : s.pc = ad b 10) {wa w e n : Word} (ha : mwA (s.getReg .x13) (s.getReg .x5) = wa) (hw : s.getMem wa = w)
    (he : s.getReg .x31 + riA w = e) (hn : (s.getReg .x5 + 18446744073709551615#64) <<< 3 + 0x172000#64 = n) (h1 : Ok wa) (h2 : Ok e) (h3 : Ok n) (hne : n ≠ e) :
    ∃ t, Stp image b 17 9 [.x5, .x6, .x7, .x28, .x29] s t ∧
      t.getReg .x5 = s.getMem n ∧
      ∀ a, t.getMem a = if a = e then s.getReg .x5 &&& s.getReg .x14 else s.getMem a := by
  subst hw; subst he; subst hn; subst ha
  refine ⟨_, ⟨symRun_reloc ms2M1 rfl (CodeAt.sub hc 10 17 (by decide)) s hpc (by
      sr_ev ms2M1.res; exact ⟨hne, h3, h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    by
      refine (SymState.toState_getReg _ s _ .x5).trans ?_
      refine Eq.trans (b := E.eval s (E.ld (E.bin .add (E.bin .sll (E.bin .add (E.reg .x5) (E.c 18446744073709551615#64)) (E.c 3#64)) (E.c 0x172000#64)))) rfl ?_
      sr_ev ms2M1.res, fun a => by sr_ev ms2M1.res⟩
  rw [SymState.toState_pc]; dsimp only [ms2M1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
end ShrincsGolfCandidate.S2769.Machine.Sr
end E1SrBatchBlk
section E1SrBatchLoop
namespace ShrincsGolfCandidate.S2769.Machine.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
set_option maxRecDepth 8000
variable {image : Image} {b : Word} {patch : BitVec 32}
proof_archive 17735 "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"
end ShrincsGolfCandidate.S2769.Machine.Sr
end E1SrBatchLoop
section E1SrBatchMark
namespace ShrincsGolfCandidate.S2769.Machine.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
variable {image : Image} {b : Word} {patch : BitVec 32}
proof_archive 1074 "rZO/btswEMb3PMU3SoAgxBltuFPrKQiyB4Ig21RIhX8EkWqsokOBAIHHoi+QtX2C7n0UPUmPlGzXSrNlEHAiP973uzvScWYaptBqVTQPuTSmRrTCHNfCOtx+0i5GtENHKzcFxXNEj8Lxa6ywi9PSyK1EVLYakRok6J9/DNIKyw9YtXrjhNFpW28Lx6Aoe3rP3Efa3rKyaKWL00bgkmw8QchLdktcYr7EursAePGZ4YF5hn7/DZE84AWbV8YJ5PuCqcAjSnJ/ot1+v4dM3pAvSes404TPpGXh7KEOQGjXGMgx3raBABK+pWHxK7SQHm9QqgWsUPW4tTHakp2E4CQJi4eUavxrHnHnWzM0IPcnEpJn4/a6yzeFZRZ8Fpr5BDEtR0zLGY/++Q2zdoXQ6F9+igScPta//PLV8dkoGgBEmdfGTnSE8e9ygFRMBcTclDnFyI/q7OQ6ZtTsnnyyo9GplCt/Kd8axlF/yjRCVFMIy2RJvFcBtn/+TmEyvSZBlP0nqceL1h2aYR7ntS/QDKxnhumMBGH0aEpJ8+ViAbYrNs7ijqpiiR/TeaYsfo1kvDuiG5baTimijj2g56I340NbS+FyUdrBzN80D17KIQiWCM//CyN2/2gq8ArMX0Q+9opXA8HFXw=="
shrincs_block mk0 := symRun {} (bm 0 1) 0x1000#64 1
shrincs_block mk1 := symRun {} (bm 2 7) 0x1000#64 7
proof_archive 8828 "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"
end ShrincsGolfCandidate.S2769.Machine.Sr
end E1SrBatchMark
section E1SrBatchFull
namespace ShrincsGolfCandidate.S2769.Machine.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
variable {image : Image} {b : Word} {patch : BitVec 32}
shrincs_block fu0 := symRun { noAlias := true } (bs 168 7) 0x1000#64 7
shrincs_block fu1 := symRun {} (bs 179 9) 0x1000#64 9
proof_archive 8007 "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"
end ShrincsGolfCandidate.S2769.Machine.Sr
end E1SrBatchFull
section E1SrBatchPairs
namespace ShrincsGolfCandidate.S2769.Machine.Sr
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2795.Machine.Base
proof_archive 3273 "rVZLjxtFEL7vr6hbPGI0Inu0ZJAIoI0EiaVwW61GY7snPbinZ9zTXttaInFCCUcO5BgpQgKO4QJnuO+P8C/hq+6eh727YoFIfnRXV9fjq1cvRE7TBY3pK0P7736g6TPr/01VnxB9Q4ktakrj8E+Tj8C5Fv7o66rQoGmyiqyJA0E0pMhQQyvm/rIy4jFYVCKaRAn93EoygzW4mXP/8me2A4JUtzZknB5od4o/z1QjTqwUEFlSvUgLXViYvn/5LdnYXaERHEgc3UYD+/m6NcVlkakj09lUHO7f/OIs9Xf5CFpbFapfmv2bX08WAO3J9lMaWQdcRCO9xarF7qnJ5ko8qsqazrJGPqvFnEafVJWiv14zUxQxMwCm8cQZ37TWNwH8zMrH+pJG+VrTjs1zp7vk1GHT2AF++1c/8UFP8dY0cL+xZj23ayPojG3lGHX2YvEks1gB/zF9UUDz9DPNBIn9WabyaWflRgrDES9BaMMpk2FAZXIUUpnwd4VLiqW4wOIK9ibsDV/qgpkXSqX1gq5mFEx7QVe9xdgc2gmCVqTNv0H9BXxjazhyEK0VO2tagoG0KCTTKO/g6dGIGUVvkstxyVrhEN0SrkNOhAeS2MUpwT9nd07S5+eHMWfahm9tHCGnD+hhTDIQZzunw2zo3Em4cNumVoVNi7yhTcH4PyR56g7+/J3ENptbJ8xtZXYpSK7gBwJCEzq/4LSb7agpyjqjdVPo5xDg2KFH5IUWrUvJrNALBxuCR5sEkHkfpXPz4zTcqmY2Qz2hiKplTOoBioSV7MLxglVRpdWOMst399+/DUfOupKZN0mZlJWucI48VyI1uQpMnbdh3znZpg0byJimbMIIzu5//IPKKDEiW8QsEIBuEle7RxLAX97C8Z5wc0nOcu+Fm/l/uHnIHHzvBzfE20NzJ24HHDX6a2YFdQ0aWKSZ3tHV9Tuu4l0tUIJVhvVttXr9DuV3s566kRMRX534ggC8aG1FpZnoQ9HLTLrTp9rVh6urmhvhjUGwWguzS1240PKpkMwQQIL2jLcgZl2n0mJrGbrRHH48stuuZ3SzYElFaB+xby1ot7g0pTmWOBzMJcxMxL0I01U0N2ve3by95g/r/TDzOuxTn3nBc0QtOB+3mUznPDFFczFI/S7EmzhklT9s5+asH/nB/KPB/5/8uLWE2kwdtbjPWXPKfg1JxpNcHsM3GAYsV1xO7IUv7tP27xT0exWklPcvSOdVXyVG6KwUaUE1rR6gjYSTOxrFlJX4OI3dfHNpt22wn1Adwb5wKsWBuU7VWueVWlDWLKcd+Q49x2mR+bQYyKN7pdPO3+s7NPU5M+gk6AxoJjAMw1IK1yl8v+A+e3cGHuYgPiznxu1hYv5T1oY3rP/4ZE2SduomQhXlILv5JHCGe0O+tg/Yqj5sA6Pr31AW/cvh4L21pKWipWkPx3e8G/AwGnkjnDAnImpJGED80FPu17hf97ZIVlH3vMC1vtlAI9RGA4phCg8jhql/KQPWfoPawZvk/MIVyXhy0tnpp8ygIjlpdXhC8nyMjqp0oL0r01Z/evTiTg9f3Hbw5Lamq9eUZGhj0mWESwg/tf8G"
end ShrincsGolfCandidate.S2769.Machine.Sr
end E1SrBatchPairs
section E1SrBatchNode
namespace ShrincsGolfCandidate.S2769.Machine.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.Specs
proof_archive 7837 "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"
end ShrincsGolfCandidate.S2769.Machine.Sr
end E1SrBatchNode
section E1SrBatchNeed
namespace ShrincsGolfCandidate.S2769.Machine.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.Specs
theorem NodeL.k {T : Tab} {s : MachineState} {i rd : Nat} {es : List PEnt} (h : NodeL T s i rd es) : NodeK T s i rd es := ⟨h.cnt, h.room, h.le, h.ents, h.nx, h.bk⟩
theorem NodeD.k {T : Tab} {s : MachineState} {i rd nF : Nat} {es : List PEnt} {us : List Nat} (h : NodeD T s i rd es nF us) (hi : 4 ≤ i) : NodeK T s i rd es :=
  ⟨h.cnt, h.room, h.rdl.trans h.le, h.ents, h.nx hi, h.bk hi⟩
variable (image : Image) (b : Word) (T : Tab)
proof_archive 2235 "pVXLbtpAFN3nK+6mil3cEX6EPNRUCmqyKUFRQO0iopKxx8QGDMJDlGWlShXZ9gu6qNSs+yH9CL6kZ2ZsbGTUonYzzNzH3DPH9x5CHlEnTse9OQ/adEY3i9mczs5pvfpERgbDtR/cxynvCV9wk4yYEoqoTb9+wtf1BUxchnXiTNDNZSoNneIs/RZlbB7QOfkhDclzPVp/+UqX6QP1KVP7PuuGFKvthegqsz6hxvrpO/xDoS0HREaEq1wH+H4AxTmck6F04pixERe3fETs0T5SrmHsy7tQcvVMMtE7qSQu/5p4bCocVb8HfzsW73nAZhHeRy0PN2ts1Th3R5zRZxw1a5e69q5ghz5KBl6RXUfR3JGQ5CjwDbILARI35bjmmWdswtORuM9ZXcxm05zphF5X3bAYsgHGoGdFHQubil/D6bDuLFzO8/T16ok6ah9NQhBSqZ4Aa1O52mORKV+79OKFgNfJsa9Xn0lYdLtMKZ76I45YQa7+aKJC2K73Gyf0kgx0o4x7i7Ihj/zlRJjsgYmZDHpBmlPTVBfmRIltomR7aJyijhOt3WjQXTJQNwAwaaJGFo2KvnxWW9lpePIIXH/TDUI9f8qvYMm2S5asonROe4VtS32FbXYr+WPUqlE+LuHdcqEK3rHHIwvUteRybKkmkqtzotZTS9E6oDujbeHdDZJs5nRZxc0W6V+4HQ/+EvzgAGyjmB/uLyQBhQSRSGgRUlpVE54dbinKtoS0mnZNQmzV0rqXY7DXZyKe66aTeQ6wStCZ7gFpDitmA/aGHLPcCeIKIQr2Hz0ddc2nZNQH3x+yzMenMXdkp/tmy6+y8wbg17AxkvxdDjwp5r4+3GVYKMmXfP9h/uzmqerNC9FDjpTiVJ2LWwSKGYlmMJ8g3eqYgbLXA7MKYiu9BFGM+b+xmLe8+A8mN61QXPbBjwVEQr974zWMOFXigH8m9bBDSAP6lS38FKwtQnMfJcrTTTb15xSBcwzzG4qjok+lbop7noJdS840n2ScjLFFibnPgKvJPi1H3XbV6qlVxTpq7xzVhUCt9kBVIIhCn13Jl9uOlAC1dZpaF9TBbW3snrfRiyDXi6CuFypkkodMdEihODkt1vbnQmB5ch0ozm8="
end ShrincsGolfCandidate.S2769.Machine.Sr
end E1SrBatchNeed
namespace ShrincsGolfCandidate.S2769.Machine.Sr.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
set_option maxRecDepth 8000
variable {image : Image} {b : Word}
proof_archive 4328 "1VZLj9tUFN73VxyEKLbisRI3mWYGUqQiFkh9qeUhMQqRY1/HJvFjrp3HtJoKCQkBK4TYFyEkQGLPvj9lfgnfub524kxmMmpXaDTOfZz3Ofc7xxcBfSbygowodieCjulT/jXJGGP9ZSp9LDM6xeaRW2AtsXoqJlgVUUazlMKoujumJzLN6Hhwi+jih28px8lD1wujRDwr3EJYlNuZRwNyfRpTRhff/wK676iwwED0dJ5QaUROBfVw9Sdryp9IkQu5ED6dyKG64xuDNbgWFfZEFA9FTC4E5/XGZCIlttjQaUQBGYoIgsleOW3TLlIYDwJ2hwXDpYsf/2iQ9SsqpXjXxYcchiIUCdxqwXYxywWdmrcyGS3gOV+lEnaJ06+ETMlYrYOb1KENedmGrIQ3c2wSbJx2t4/YKl/A16L7UfGF8Ow0YMWHXTKcr/E9YK53BtR+97BrsjtyLhDhX+n1P6vaRygY0PgMsuSSTrxHFih+rgQqolGUfGM1T1zf3zpRqpHNMF2SoRTWGtoUyDQmGcws9sqOU38kTsExmqHGxmeUxmLiwjU2+kD5h4U5hEmhuxBs38qO8gcFDhTppRB6cXYpho0yNMKZjuMs5V2MHQg4RVVcQdwM7Mdx9jizxaktFu6MjPtRgm0+K+aNA0Si3K/4ZHcWoNM0d1yH0UF5xfHayI9ST8iS8oIrb7VRbKuN+jLr5OVRnFGazM7oRBsOozhHSb32PsH/5zfL5FDXw/58qTCqhO3JrvL22uSqgzCsaVuco4FKI3upk1/RJRsWaMpOv9s9vNvttu/euds+6vU6h53Dnbzz98G8DuRVfFuWMRQaFVerTK/KIL2nLIEFAJO1WNik3v8OlhINqgsukTqTyGU2i8D/wb3aak5FKDho6m4UBbm6V1lfE26/i2KZMpDn9KKG63N6oeEaqy24PkdJ6kvgGArvN5JmCTJBJNEQjt8Ew4meFZlG8TE5ewG3hMyWUwFmA+L3IHxpbC68NPFvZK0BReb1Ft9RFr9tC2j13sQfDUWqG1f2cColbaRO102UFIDAnMKMcXJcuFFCF6/+mlsUWhRfvPqbKcs8aqLx2chzc5GTKuyrUwLS1/9uiATOTy1KtEgd7TmKB4G1C+kmuXr4XLRRMMpSKBiaZW6kCJAILQTfntWzZmLEvUH/hLacJ1rKlNdQAxdsiba/PsYGRYnpYATgHdyjlbm1rTLJhy4foam6ZmUdx9aij0aQXZoFU6ewvlIEOewBPy+X5nmUTCiUCrQaSItiYsweuYk/LIMkVq5X6LDj61hO5RfE+cKLfFF6uOEVsmOR1qYFh8oWiA9cFA3LtwAtI7UbstE+ZrQHKUr4+hnt8oSWBgFN6/OgXKkHUP0yc714swnu8bRRTkc7JhTYYV4/7U3VA9Gj2oa0Dt2+fZtevnzZ4a557URYwsENpsLykuVLGlSVc8WT2PnSjVrgTRw3Vf68ME2BCJeHZmOxzuENMoTKXrMua9byt0wcACy5PM9GahNtwNSiBCmmjmh5q+ojjD/2GE/HC/e3ko0Kw3nlCpZ7XTkv88UDwHWIZ+o2JVWH4oJgN6rdUWPntBvbvu4QZ4LLWD2gSgk6Qc8EIZvvVGDCf8COBY9vSbrNcqrJpxSwTey0owI7rYC7QZ5pcqPXAoGh078O3ILFXEZzCuNtQMfXtTzL9SxvaoUdhSWyAxzBf+ZpXA4rmFfDi3T5THZUvCpsw3wn7PwsjoFudmdo1sRHNfHRbmKnQY4oV/RYXsHQZOnXHP2rGZw1Q8rRZVyZ3wBXypFPLl2AwREj8zwJ0pmvX1xjigIXAObip99pGRUhiR29Dl/fmlj+xJog2o6KdoZz6SDi+F84OuJcVXMWl05V9utmUApxW77ltSZWNY2uF2FHNyYtXTdPpcQdVq1MVlTS2dP7VNd7rrpe7NDzddvrYKMNfhtH8RT+D35q8QuHXWjj0y+fCGqCA/Af"
macro "proveRowTest" hc:ident fst:ident fr:ident snd:ident sr:ident p:num mid:num tip:num lo:num hi:num : tactic => `(tactic| (
  apply twoTests (by decide)
  · intro s hp
    refine ⟨_, ⟨symRun_reloc $fst rfl (CodeAt.sub $hc $p 2 (by decide)) s hp trivial, ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
    rw [SymState.toState_pc]
    dsimp only [$fr:ident, E.eval]
    exact pcF (eqZero _ $tip (by decide) (by decide)) rfl rfl
  · intro s hp
    refine ⟨_, ⟨symRun_reloc $snd rfl (CodeAt.sub $hc $mid 3 (by decide)) s hp trivial, ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
    rw [SymState.toState_pc]
    dsimp only [$sr:ident, E.eval]
    exact pcF (cmpZero (s.getReg .x8) $lo $hi (by decide) (by decide) (by decide)) rfl rfl))
macro "proveRowLoad" b:ident hc:ident run:ident res:ident p:num last:num : tactic => `(tactic| (
  intro s hp hm
  have st := symRun_reloc $run rfl (CodeAt.sub $hc $p 1 (by decide)) s hp (by
    first | exact trivial | simp only [Result.obligs, $res:ident, Oblig.all, Oblig.holds, Addr.eval, E.eval]; exact hm)
  have ep : (Result.pc $res).eval s + (ad $b $p - 0x1000#64) = ad $b $last := by
    dsimp only [$res:ident, E.eval]
    exact bv_reloc_off _ _ _ _ rfl
  refine ⟨_, ⟨2,2,le_rfl,le_rfl,st.trans (Steps.of_ret $hc $last rfl _ ep)⟩, rfl,
    SymState.regsPreserved rfl s _, fun _ => rfl, rfl⟩))
shrincs_block first6 := symRun {} ((CODE_ms_fix.drop 6).take 2) 0x1000#64 2
shrincs_block next6 := symRun {} ((CODE_ms_fix.drop 8).take 3) 0x1000#64 3
theorem test6 (hc : CodeAt image b CODE_ms_fix) : Test image b 6 13 .x6 412 206 256 := by
  proveRowTest hc first6 first6.res next6 next6.res 6 8 412 206 256
shrincs_block first13 := symRun {} ((CODE_ms_fix.drop 13).take 2) 0x1000#64 2
shrincs_block next13 := symRun {} ((CODE_ms_fix.drop 15).take 3) 0x1000#64 3
theorem test13 (hc : CodeAt image b CODE_ms_fix) : Test image b 13 20 .x6 992 496 512 := by
  proveRowTest hc first13 first13.res next13 next13.res 13 15 992 496 512
shrincs_block rd11 := symRun {} ((CODE_ms_fix.drop 11).take 1) 0x1000#64 1
shrincs_block rd18 := symRun {} ((CODE_ms_fix.drop 18).take 1) 0x1000#64 1
shrincs_block rd20 := symRun {} ((CODE_ms_fix.drop 20).take 1) 0x1000#64 1
theorem cap6 (hc : CodeAt image b CODE_ms_fix) :
    Load image b 6 .x6 16 12 (choose 412 206 256 12 (choose 992 496 512 9 (fun _ _ w => w))) := by
  refine (test6 hc).branch (k := 7) (by decide) ?_ ?_ (by decide)
  · proveRowLoad b hc rd11 rd11.res 11 12
  refine (test13 hc).branch (k := 2) (by decide) ?_ ?_ le_rfl
  · proveRowLoad b hc rd18 rd18.res 18 19
  · proveRowLoad b hc rd20 rd20.res 20 21
shrincs_block first22 := symRun {} ((CODE_ms_fix.drop 22).take 2) 0x1000#64 2
shrincs_block next22 := symRun {} ((CODE_ms_fix.drop 24).take 3) 0x1000#64 3
theorem test22 (hc : CodeAt image b CODE_ms_fix) : Test image b 22 29 .x5 412 206 256 := by
  proveRowTest hc first22 first22.res next22 next22.res 22 24 412 206 256
shrincs_block first29 := symRun {} ((CODE_ms_fix.drop 29).take 2) 0x1000#64 2
shrincs_block next29 := symRun {} ((CODE_ms_fix.drop 31).take 3) 0x1000#64 3
theorem test29 (hc : CodeAt image b CODE_ms_fix) : Test image b 29 36 .x5 992 496 512 := by
  proveRowTest hc first29 first29.res next29 next29.res 29 31 992 496 512
shrincs_block rd27 := symRun {} ((CODE_ms_fix.drop 27).take 1) 0x1000#64 1
shrincs_block rd34 := symRun {} ((CODE_ms_fix.drop 34).take 1) 0x1000#64 1
shrincs_block rd36 := symRun {} ((CODE_ms_fix.drop 36).take 1) 0x1000#64 1
theorem cap5 (hc : CodeAt image b CODE_ms_fix) :
    Load image b 22 .x5 16 12 (choose 412 206 256 12 (choose 992 496 512 9 (fun _ _ w => w))) := by
  refine (test22 hc).branch (k := 7) (by decide) ?_ ?_ (by decide)
  · proveRowLoad b hc rd27 rd27.res 27 28
  refine (test29 hc).branch (k := 2) (by decide) ?_ ?_ le_rfl
  · proveRowLoad b hc rd34 rd34.res 34 35
  · proveRowLoad b hc rd36 rd36.res 36 37
shrincs_block first38 := symRun {} ((CODE_ms_fix.drop 38).take 2) 0x1000#64 2
shrincs_block next38 := symRun {} ((CODE_ms_fix.drop 40).take 3) 0x1000#64 3
theorem test38 (hc : CodeAt image b CODE_ms_fix) : Test image b 38 45 .x31 412 206 256 := by
  proveRowTest hc first38 first38.res next38 next38.res 38 40 412 206 256
shrincs_block first45 := symRun {} ((CODE_ms_fix.drop 45).take 2) 0x1000#64 2
shrincs_block next45 := symRun {} ((CODE_ms_fix.drop 47).take 3) 0x1000#64 3
theorem test45 (hc : CodeAt image b CODE_ms_fix) : Test image b 45 52 .x31 992 496 512 := by
  proveRowTest hc first45 first45.res next45 next45.res 45 47 992 496 512
shrincs_block rd43 := symRun {} ((CODE_ms_fix.drop 43).take 1) 0x1000#64 1
shrincs_block rd50 := symRun {} ((CODE_ms_fix.drop 50).take 1) 0x1000#64 1
shrincs_block rd52 := symRun {} ((CODE_ms_fix.drop 52).take 1) 0x1000#64 1
theorem mask (hc : CodeAt image b CODE_ms_fix) :
    Load image b 38 .x31 24 12 (choose 412 206 256 0 (choose 992 496 512 0 (fun _ _ w => w))) := by
  refine (test38 hc).branch (k := 7) (by decide) ?_ ?_ (by decide)
  · proveRowLoad b hc rd43 rd43.res 43 44
  refine (test45 hc).branch (k := 2) (by decide) ?_ ?_ le_rfl
  · proveRowLoad b hc rd50 rd50.res 50 51
  · proveRowLoad b hc rd52 rd52.res 52 53
shrincs_block first54 := symRun {} ((CODE_ms_fix.drop 54).take 2) 0x1000#64 2
shrincs_block next54 := symRun {} ((CODE_ms_fix.drop 56).take 3) 0x1000#64 3
theorem test54 (hc : CodeAt image b CODE_ms_fix) : Test image b 54 61 .x31 412 103 128 := by
  proveRowTest hc first54 first54.res next54 next54.res 54 56 412 103 128
shrincs_block first61 := symRun {} ((CODE_ms_fix.drop 61).take 2) 0x1000#64 2
shrincs_block next61 := symRun {} ((CODE_ms_fix.drop 63).take 3) 0x1000#64 3
theorem test61 (hc : CodeAt image b CODE_ms_fix) : Test image b 61 68 .x31 992 248 256 := by
  proveRowTest hc first61 first61.res next61 next61.res 61 63 992 248 256
shrincs_block rd59 := symRun {} ((CODE_ms_fix.drop 59).take 1) 0x1000#64 1
shrincs_block rd66 := symRun {} ((CODE_ms_fix.drop 66).take 1) 0x1000#64 1
shrincs_block rd68 := symRun {} ((CODE_ms_fix.drop 68).take 1) 0x1000#64 1
theorem childMask (hc : CodeAt image b CODE_ms_fix) :
    Load image b 54 .x31 88 12 (choose 412 103 128 0 (choose 992 248 256 0 (fun _ _ w => w))) := by
  refine (test54 hc).branch (k := 7) (by decide) ?_ ?_ (by decide)
  · proveRowLoad b hc rd59 rd59.res 59 60
  refine (test61 hc).branch (k := 2) (by decide) ?_ ?_ le_rfl
  · proveRowLoad b hc rd66 rd66.res 66 67
  · proveRowLoad b hc rd68 rd68.res 68 69
shrincs_block first70 := symRun {} ((CODE_ms_fix.drop 70).take 2) 0x1000#64 2
shrincs_block next70 := symRun {} ((CODE_ms_fix.drop 72).take 3) 0x1000#64 3
theorem test70 (hc : CodeAt image b CODE_ms_fix) : Test image b 70 77 .x6 412 206 256 := by
  proveRowTest hc first70 first70.res next70 next70.res 70 72 412 206 256
shrincs_block first79 := symRun {} ((CODE_ms_fix.drop 79).take 2) 0x1000#64 2
shrincs_block next79 := symRun {} ((CODE_ms_fix.drop 81).take 3) 0x1000#64 3
theorem test79 (hc : CodeAt image b CODE_ms_fix) : Test image b 79 89 .x6 412 206 256 := by
  proveRowTest hc first79 first79.res next79 next79.res 79 81 412 206 256
shrincs_block first91 := symRun {} ((CODE_ms_fix.drop 91).take 2) 0x1000#64 2
shrincs_block next91 := symRun {} ((CODE_ms_fix.drop 93).take 3) 0x1000#64 3
theorem test91 (hc : CodeAt image b CODE_ms_fix) : Test image b 91 101 .x15 412 206 256 := by
  proveRowTest hc first91 first91.res next91 next91.res 91 93 412 206 256
shrincs_block first103 := symRun {} ((CODE_ms_fix.drop 103).take 2) 0x1000#64 2
shrincs_block next103 := symRun {} ((CODE_ms_fix.drop 105).take 3) 0x1000#64 3
theorem test103 (hc : CodeAt image b CODE_ms_fix) : Test image b 103 113 .x15 412 206 256 := by
  proveRowTest hc first103 first103.res next103 next103.res 103 105 412 206 256
shrincs_block first115 := symRun {} ((CODE_ms_fix.drop 115).take 2) 0x1000#64 2
shrincs_block next115 := symRun {} ((CODE_ms_fix.drop 117).take 3) 0x1000#64 3
proof_archive 1243 "lVPbattAEH33VwwEgkSFkJTEdt2G4qR5SGma4JT2wRgjSyNL1Lqwu3GUl1AolPS131Dof/lLenalqHYJpUUPO5rLOTNnZ1XKpeCcFEvl+0dkpRGN6LSMeawoy8Ml04JOL1+fzXM5T7LaRvQ9cruYLvKDPrl1nw79gHzvAP9DGh3T4q5HVIlyzZPy1hQBPMlEw/RouIIlFVwbZ3san0H2B9uovUpk61AxqbZtwWrwDz1bWVwj5V2oYKe3Ovt3eIrg7BUdkyxzJq/2PO9g6PUHeweBjQGILImCizBKs4KvFeg1SAWfdKsIdWEMPoBAG5N/rbiSbSMYA58lXcnq6lQbS1YTXkKvAe3v79P9/b2/1z+07U6xNFwzpQnwE1ZR2gG1DVruIpT6eDN+OwGMZ6C8PT/YwiAStzRtJHENzDw08msh5gQJJKXV7AWJZNVR6jFLEWdFKO70DMj5K9mxIaK2rf8ZETVZXtF0m82hnPNS3I3F8ibnQskP4SqLjXccRSylQ1xzdF5IJU6Es3MhmhqMDmCXxVmtuIj9YAYirsNINRfiSj0SdMWcVuMRnKxobvdiTugkC+FvtB7RuT5xzQvYH9ElzKpbIAELbLDKJOkSRnQlSiRpVTYPn+nPpXF21qWizdfvdPlpR67n9IwAaZvY5uELKceINbkpui1QeAuI/STVoG2V+9tqmxz45RXeEos1xzSFam4dDGcGBvFmu3WzoQM8AF3gTYWPqObHbslaFtHdupUlO80Hnu2qEgqhXD9ZXRZ4fdp8+7GTN3xM0wlPBl5ScNTXT7yg4HAQeHoaXmENtWW39AStui6fErH3Cw=="
shrincs_block rd75 := symRun {} ((CODE_ms_fix.drop 75).take 1) 0x1000#64 1
shrincs_block rd77 := symRun {} ((CODE_ms_fix.drop 77).take 1) 0x1000#64 1
proof_archive 1608 "zVPBbtNAEL3zFU9Cqmx1sZzQ2kkgSFXpsQS1x6qy1vY6tmLHkXeTJj1USEiocOIPKiEk4Au48yn+EmbXcZqiAEdwlMQ7O+/tzLy3KhVlJQrINEsUrDTCAMdlLI4UsoKPBUIcj16eBIUMkmxpw5KUcMqjNJuKc8WVoFA6o5h0ZhGG4DEhfFdHC4qOJoRwxkKdiTGcZR/7OHAfewe2jcEj0FPfvoViOJtP1+dJKPgU/gLVMG7Bfezt7eHm5qZDFCaH4vJ1JaSoFiLGhbP0Lg0D7Rl6wKpv34AzYiOaU+qUt5xmYa+P2pzhYbhGAlnyoPquazuqfMUVMRx0ugbZdT3U7z8/yOu1aTph58ZzdA89qFRM8ZRa2Rwocinui9s9OQyGCFcEKUPFsynqu69zpn85ixiPWDRhaX33jWHCUDDMIlpojBJS+S5IYYl0RviULwQqrvcmZrhWuEIsoiwW9ma73273f9mWszxTQZZIUD8kVP3hE0V/fG9wUmmcXBUkbFCJvIxQxf4hqiSH1fjLkfNQV0PRzja3jbnms1SVLTKe22Y4hlRon2kahxQnczhiwXPK3ofV2O4QT+AuO67bDKp1o7cZmX5imRUzlNN8hYuWjOHEkF0+g1jySCFcNFUHZZIgWH+oeMNRiYTcr0ceNIPf77KIvtRDWYgxv39JHVXxqSQlVftWCeWbtj0zjIC6sm2t17o8wlZXuKjffSRtqB5KIilb9PmqMLeOit42vhXlZai7NDfANsxzBPb2XGEldMkCXGP4Atc2g15e6UWBK6YhVMVfJfR3SujvlnAz862Rnwk5z5VThnk2prlrykaBkY44PM/b17TMY4ofxXFlxGlFIlB/I1Ra7DCI/zuD+LsN0vuTQfx/ZZDe/2WQ7XP71Bb9F83x2jc/AQ=="
shrincs_block rd84 := symRun {} ((CODE_ms_fix.drop 84).take 4) 0x1000#64 4
shrincs_block rd89 := symRun {} ((CODE_ms_fix.drop 89).take 1) 0x1000#64 1
proof_archive 1451 "zZJNbtswEIX3PcUA3UgIK9iG41gpXCBJs06RAN0YgUCRlEVYFAWS8t8BuuiqNwiQVXuC7nsUn6RDyZbdIm2BIIvKsETOSG8eZz6XC22EgjodQZAzOIcrzcWFA6noTEAKVzfvrxNlk0yuQsxeSmq73FkM0WoEp6PXoyGcTyBdvwKQpTMaLOQV5Ar3OnVUlrB9+FoTf6eEEcoIm5N8+/CNwJyAIlAx3HgNJ6xDXbTiJfD7nC4EGOpzcyzXhyBdAxdMchF26Xifjn9L26qQLpGZBeqwCGw/P2L0x/f2O+v8d3atbusyMaLQDAwfD8FkBQRtIyJbp94NRofH2iHUXi9ozuwvK1UFuizWML0Vti5cpNNCzixpJCMjcHXjIxEtiv0y1wXH+AXnJhILivHr3dPE929BrChz2MawqdFYFhVOYa8YVax5Hb2cQEA5zgR9voHeqt/r9XAqIUygDY+7AfmLH7k92Gtrd3XTRduTRGcZJLsftqbRMCKTpfADTdqxnpwShn/skFZiRg+LPHKGlhYC6/arOycqG+kM9V3T3HHT8gRPF4aeip1N1DBLmG4/fUEC0Be+hMB0Kmt156gTaH5mP+AJhFkIDgErdOpPO0U4CTIxGN+HjX4NSXg8QwiyusSqG5i8g01IwG+XfqNgSX6pHuMh8YmkXkr3UbCIcp4wrRQMhmcD3+rWHpr/J1/xk3zF0H8+X/GL8xX/ia/4Sb7i3t/4il+CrwHyNXgeX+ju/+VrB9RGGJ0gVS1oHXAHrH4C"
shrincs_block rd96 := symRun {} ((CODE_ms_fix.drop 96).take 4) 0x1000#64 4
shrincs_block rd101 := symRun {} ((CODE_ms_fix.drop 101).take 1) 0x1000#64 1
proof_archive 1465 "zZLPjtMwEMbvPMVIXBKtidqoW8iiIu0ue160K3GpVpFjO43VOI5sp/8egAMn3mAlTvAE3HmUPgnjpE0LqkBaONCqjT0Tf/N55ucKoY1Q0GTDcwgKBhdwrbm4dCAVnQnI4Pr27U2qbJrLVYjZK0ltn0uGEK3w4Pn4+XgEFxPI1s8AZOWMBgtFDYXCvc4clRVsH780xP9TwghlhM1JsX38SmBOQBGoGW68hhPWoTB68RJ4vqALAYb63NzXgyBbAxdMchH26WSfTn5J27qULpW5BeqwCGw/fsbo92/dOev8ObtWd02VGlFqBoYnYzB5CUHXicg2mXeD0dGxdgiN1wvaO/uPlaoGXZVrmN4J25Qu0lkpZ5a0kpERuLr1kYiW5X5Z6JJj/JJzE4kFxfjN7mmSh9cgVpQ5bGPY1mgtixrHsFeMata+jl7OIKDcD2UML2CwGg4GA5xKCBNow7jvJ+Q//MjuwV9XvC+cLbqmpDrPId19sTethhG5rISfaNrN9eycMPxhi7QSM3pYFJEztLIQWLdf3TtR20jnqO98d7093/QU7xeGnoudTxQxS5huP3xCBtAYvoTI9DJrde+oE+h+Zt/hFYRZCA4BK3Xmrzv1fBLEIn71ELYFGkjD4zFCkDcVlt3A5A1sQgJ+u/QbBUvyU/kEr4lPhPVKuveCRZTzlGmlIB69jH23O3/o/k+IDQfDU4z58PDJkOHpf03ZTvIEZt7qac7i33DWW/w70GIELX4qaPH/DNqOrI0wOkW8OuJ68g58/QA="
shrincs_block rd108 := symRun {} ((CODE_ms_fix.drop 108).take 4) 0x1000#64 4
shrincs_block rd113 := symRun {} ((CODE_ms_fix.drop 113).take 1) 0x1000#64 1
proof_archive 1473 "zZLPbtNAEMbvPMVIXGx1sWInhaQoSG3puaiVuESVtd5dx6t4vdbuOn/6ABw48QaVOMETcOdR8iTM2okbUARS4YCj2Lsz9jffzvxcIbQRCsosPoWgYHAGl5qLcwdS0bmADC6v316lyqa5XIeYvZDU9rl4MIRojV8Ok+cvR3A2hWzzDEBWzmiwUNRQKNzrzFFZwfbhS0P8nRJGKCNsQYrtw1cCCwKKQM1w4zWcsM4roxuvgQIFXQow1CcXviAE2Qa4YJKLsE9P9unJL2lbl9KlMrdAHVaB7cfPGP3+rfvOOv+d3aibpkqNKDUDw+PBGExeQtA1I7JN5u348OhQPYTGKwbtsf1lpapBV+UGZjfCNqWLdFbKuSWdaGQELq99KKJluV8WuuQYP+fcRGJJMX61e5rJ3WsQa8octjJsi7SuRY2z6CWjmrXvo5sTCChvRzOGFzBYx4PBAGcTwhS6eJz0c/IXP3B8YLGr39fOll1rUp3nkO5+2KBWxIhcVsIPNu3Ge3JKGP6xTVqJOX1cFJEztLIQWLdf3TpR20jnqO/aFqM/3/kUjxiGHo+dURQxK5htP3xCEtAYvoTk9DIbdeuoE+h+bt/hEYRZCg4BK3XmzzvzmBKEIxnfhW2BBtLwcJQQ5E2FZe9h+gbuQwJ+u/IbBSvyU/kJHhOfyOyFdO8FiyjnKdNKQTJ6lfh2d/7Q/R9Bi4dHQcNw/HTQ4uE/B62TPAYaWj0O2uh3oO0t/h1oCYKWPBW00f8M2o6se2F0inh1xPXkPfL1Aw=="
shrincs_block rd120 := symRun {} ((CODE_ms_fix.drop 120).take 5) 0x1000#64 5
shrincs_block rd126 := symRun {} ((CODE_ms_fix.drop 126).take 1) 0x1000#64 1
proof_archive 2038 "1VTBbtNAEL3zFU9CqmzVWHFau01JkUrpsRS1gktVWWt7HVux48i7SZMeKiQkVDjxB5UQEvAF3PmUfAmz69i4VQMS7QUncbyzM+/NzL6xTHhR8hxhkmbR6wBGEmIH+0XE9yTSnA04AuwfvTjwc+HH6cyEIcjhkFHAiJ9IJjmZkjHZhD0OsQsWUYTjuMqck/loSCH2gMtjPoA962EdTrfz2Ns0Tew8Al2Lq3eQFo4noyWjgCQEsn+FrEBbAA7W1tZweXnpEIb2Ibt4VXLByymPcGrPPMuedbfp5p5pLHLSRICxuHoLZhEs4R1S3awG1wuz7ZrGNxLvdkxbFi+ZpIhNp6uZnc4GFh++3PDbrt2Uw50bfWrANmTCR0sqVPlUbh7hdze3dIuoV01yK5q47FKz5d7sFhH1+31s1Ew8E/w22z0p6KR3dhHMiaIIJEtHWFx/m1jqzqzQYqEVDq1kcf3dwtBCbmEc0kLFSC4kKQWkOYFkTAAJm3KUTG0O9VkbwRwRD9OIm812r97u3doW4yyVfhoLUJdJN4uPn8n680cVJ6SKE/OchOaXPCtClBGViDLOYFSSt8UkUOkos9tGNzFRiIYuU10izccoRtkcp8dcTDJpF0GWDoRVgdqkRwtHymSzLKsfkyKLyL4XRaXNp4zsB8v/snf2FHzGQokkNzWJzpqr0WogaRq0P2WzDqMaNUr1CTozp9OpTqsewa7bnIu6olbGrRQr/oY7mFat8Ys4hr/8UIM0SMljGnp1sH51vOueFdKP2lTkfMB+PyS2LNlIkKJk/XQi+VjYRUz4smqxqzvvU4mmqeSxTJRAynOcLt5/IiVQYuREymlg5rl+61D27ak3wqwIVL16/LXw1d09MzXJBL7ZPk4YMb1tfFxg9xkuTAtqea4WOc51be0semShf5Lu81S+4aHNosgPizxvBrVOsxU1rKavRVo5UaX0/bsuvbt16cG5hy69h9elt1KX3gpdbv1Rl95D6LJLuuz+qy63/jddrlCfu1J8vwA="
end ShrincsGolfCandidate.S2769.Machine.Sr.Row
namespace ShrincsGolfCandidate.S2769.Machine.Sr.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
set_option maxRecDepth 8000
variable {image : Image} {b : Word}
shrincs_block clear0 := symRun {} ((CODE_ms_fix.drop 0).take 2) 0x1000#64 2
shrincs_block clear2 := symRun {} ((CODE_ms_fix.drop 2).take 1) 0x1000#64 1
shrincs_block clear4 := symRun {} ((CODE_ms_fix.drop 4).take 1) 0x1000#64 1
proof_archive 2831 "1ZbLbtNAFIb3PMWREJUtjGW7TgpFBUHJjlLUVrCoKmtiTxJDfKlnnDpdVEhICLFiwb4SG+AJ2PMoeRL+sZ3UaVKgUisgURzPycy5/d94kmbhiElOcsCTjEfkDznLOoekFbROL5Ms0Gn9BuG1GaXbqckPTT5iQ9IehzGGLAiqcUH2Xddtr7mutba6Zt1rtWzHcm+2XZ0sXGmDZJZzmrz7RIUpk2dMwuTaDq1vUHeMANkR7dch4M+gyn9173cMrPwIm3zB/Wq5F8avjHkLkjmAJ3/A4j5HAXWc20tT0+nWor1tt5GWtZgm3A7YiKtsCzMUTyUMScT77MZc3/a4kKQNfLRuMwn4I0lhxJBLlza3n3S8SHi9sNBJE5iwxfxBGPNdie7DNEhhE2bqIyALsMKaNn7y/i3lBu3KdObNIS3swY3Z53KH98ksHEufayvSisklPhScHJ32zaJ9QIJyePtSelV+3xAzKFdOtlABw1JxNpgJw3tIkyanXz1DXcU42sljL+PDxK+qtijrgYiqYlPkXUIHLJVkd0wB98OA6zqCo0QJ2kIl6UM42x1HZfVmxvviecYFz0Y8KJ0J8ian3xpTIh51Dr2k58XhsDGjBmc2TSblt5f6ioRAhFFKSTwc036VKUIJgzolV2oGL5gvKfX3SJuBP99VvYyGz7zSjidS7l+V1k5Ta6m05qmo/Qk0Enoq4UhWaxoZ2rSyskInJye22mVqzs5cM6fCy4bwWq28XK68XoeaxSj3RNG2LbxUlCkZ5Y4A8BgvQuEsg8Ih+2Ioph656k7lQ8mFkqtHjMBO1qp20R0kZFfp6NMmrs4SW6K8M6f8/Vr47qhKGWD1yKvfSutz2AtpyozFgrRSGRMcZlyqilbLMj0krRvq9ndUG9TLYzqijQfVbFwUxnNsuVfKlvsfsBUEq5dhy13Glns5ttwL2HKXstX6FVvuNbHVuga2OnFwLQfUAlgu3n8brD85I5vwlaflsidd0pUsjJVgOIgH+ERorPr17NRHTxVwU9BQMn4e5KgdJpEOQ/xj6Qli6rShyYfPsP743nCMBr42KIVqhipz1AxQPxAQIqfS3/TgKtchSJbHNUTwgT2gzsRUZVqCAoQaG+NgZq+XZKQpbjw6VuQc6+eGDao0Rkf6lNYI91WelynF+cdL+Qk="
end ShrincsGolfCandidate.S2769.Machine.Sr.Row
