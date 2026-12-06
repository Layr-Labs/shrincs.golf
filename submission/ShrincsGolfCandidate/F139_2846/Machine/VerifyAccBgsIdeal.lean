import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsModel

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsModel

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.VerifyBgsRound

set_option maxRecDepth 15000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

open private follow remainingRounds from ShrincsGolfCandidate.F139_2846.Machine.VerifyBgsIdeal

private theorem round_0_eq (d : HMsgDecoded) (sig : Sig) (c : NodeC) :
    roundProgram d sig 0 c = climbGL4 (tree d) 0 d.uInit.val (d.edges11 0).val (r0Digit d.rk0) sig.bgs0 c := by
  have hg : guarded (0 : Fin 12) = false := rfl
  have hd : depth (0 : Fin 12) = 4 := rfl
  have h0 : (bgsOwner d (0 : Fin 12)).addr = d.uInit.val :=
    (congrArg OccOwner.Owner.addr (bgsOwner_zero d)).trans (initOwner_addr d.uInit)
  simp only [roundProgram, guardProgram, hg, hd, Bool.false_eq_true, if_false, if_true,
    climb, climbGL4, climbG4, climbG3, climb4, pure_bind, bind_pure, bind_assoc, h0]
  rfl

private theorem round_1_eq (d : HMsgDecoded) (sig : Sig) (c : NodeC) :
    roundProgram d sig 1 c = climbGL4 (tree d) 1 (owner d 1) (d.edges11 1).val (rglDigit (d.rkGL 0)) (sig.bgsHi 0) c := by
  have hg : guarded (1 : Fin 12) = false := rfl
  have hd : depth (1 : Fin 12) = 4 := rfl
  simp only [roundProgram, guardProgram, hg, hd, Bool.false_eq_true, if_false, if_true,
    climb, climbGL4, climbG4, climbG3, climb4, pure_bind, bind_pure, bind_assoc]
  rfl

private theorem round_2_eq (d : HMsgDecoded) (sig : Sig) (c : NodeC) :
    roundProgram d sig 2 c = climbGL4 (tree d) 2 (owner d 2) (d.edges11 2).val (rglDigit (d.rkGL 1)) (sig.bgsHi 1) c := by
  have hg : guarded (2 : Fin 12) = false := rfl
  have hd : depth (2 : Fin 12) = 4 := rfl
  simp only [roundProgram, guardProgram, hg, hd, Bool.false_eq_true, if_false, if_true,
    climb, climbGL4, climbG4, climbG3, climb4, pure_bind, bind_pure, bind_assoc]
  rfl

private theorem round_3_eq (d : HMsgDecoded) (sig : Sig) (c : NodeC) :
    roundProgram d sig 3 c = climbGL4 (tree d) 3 (owner d 3) (d.edges11 3).val (rglDigit (d.rkGL 2)) (sig.bgsHi 2) c := by
  have hg : guarded (3 : Fin 12) = false := rfl
  have hd : depth (3 : Fin 12) = 4 := rfl
  simp only [roundProgram, guardProgram, hg, hd, Bool.false_eq_true, if_false, if_true,
    climb, climbGL4, climbG4, climbG3, climb4, pure_bind, bind_pure, bind_assoc]
  rfl

private theorem round_4_eq (d : HMsgDecoded) (sig : Sig) (c : NodeC) :
    roundProgram d sig 4 c = climbGL4 (tree d) 4 (owner d 4) (d.edges11 4).val (rglDigit (d.rkGL 3)) (sig.bgsHi 3) c := by
  have hg : guarded (4 : Fin 12) = false := rfl
  have hd : depth (4 : Fin 12) = 4 := rfl
  simp only [roundProgram, guardProgram, hg, hd, Bool.false_eq_true, if_false, if_true,
    climb, climbGL4, climbG4, climbG3, climb4, pure_bind, bind_pure, bind_assoc]
  rfl

private theorem round_5_eq (d : HMsgDecoded) (sig : Sig) (c : NodeC) :
    roundProgram d sig 5 c = climbG4 (tree d) (owner d 5) (d.edges11 5).val (rgDigit d.rkG5) sig.bgs5 c := by
  have hg : guarded (5 : Fin 12) = true := rfl
  have hd : depth (5 : Fin 12) = 4 := rfl
  simp only [roundProgram, guardProgram, hg, hd, Bool.false_eq_true, if_false, if_true,
    climb, climbGL4, climbG4, climbG3, climb4, pure_bind, bind_pure, bind_assoc]
  rfl

private theorem round_6_eq (d : HMsgDecoded) (sig : Sig) (c : NodeC) :
    roundProgram d sig 6 c = climbGL4 (tree d) 6 (owner d 6) (d.edges11 6).val (rglDigit (d.rkGL 4)) (sig.bgsLo 0) c := by
  have hg : guarded (6 : Fin 12) = false := rfl
  have hd : depth (6 : Fin 12) = 4 := rfl
  simp only [roundProgram, guardProgram, hg, hd, Bool.false_eq_true, if_false, if_true,
    climb, climbGL4, climbG4, climbG3, climb4, pure_bind, bind_pure, bind_assoc]
  rfl

private theorem round_7_eq (d : HMsgDecoded) (sig : Sig) (c : NodeC) :
    roundProgram d sig 7 c = climbGL4 (tree d) 7 (owner d 7) (d.edges11 7).val (rglDigit (d.rkGL 5)) (sig.bgsLo 1) c := by
  have hg : guarded (7 : Fin 12) = false := rfl
  have hd : depth (7 : Fin 12) = 4 := rfl
  simp only [roundProgram, guardProgram, hg, hd, Bool.false_eq_true, if_false, if_true,
    climb, climbGL4, climbG4, climbG3, climb4, pure_bind, bind_pure, bind_assoc]
  rfl

private theorem round_8_eq (d : HMsgDecoded) (sig : Sig) (c : NodeC) :
    roundProgram d sig 8 c = climbGL4 (tree d) 8 (owner d 8) (d.edges11 8).val (rglDigit (d.rkGL 6)) (sig.bgsLo 2) c := by
  have hg : guarded (8 : Fin 12) = false := rfl
  have hd : depth (8 : Fin 12) = 4 := rfl
  simp only [roundProgram, guardProgram, hg, hd, Bool.false_eq_true, if_false, if_true,
    climb, climbGL4, climbG4, climbG3, climb4, pure_bind, bind_pure, bind_assoc]
  rfl

private theorem round_9_eq (d : HMsgDecoded) (sig : Sig) (c : NodeC) :
    roundProgram d sig 9 c = climbGL4 (tree d) 9 (owner d 9) (d.edges11 9).val (rglDigit (d.rkGL 7)) (sig.bgsLo 3) c := by
  have hg : guarded (9 : Fin 12) = false := rfl
  have hd : depth (9 : Fin 12) = 4 := rfl
  simp only [roundProgram, guardProgram, hg, hd, Bool.false_eq_true, if_false, if_true,
    climb, climbGL4, climbG4, climbG3, climb4, pure_bind, bind_pure, bind_assoc]
  rfl

private theorem round_10_eq (d : HMsgDecoded) (sig : Sig) (c : NodeC) :
    roundProgram d sig 10 c = climbGL4 (tree d) 10 (owner d 10) (d.edges11 10).val (rglDigit (d.rkGL 8)) (sig.bgsLo 4) c := by
  have hg : guarded (10 : Fin 12) = false := rfl
  have hd : depth (10 : Fin 12) = 4 := rfl
  simp only [roundProgram, guardProgram, hg, hd, Bool.false_eq_true, if_false, if_true,
    climb, climbGL4, climbG4, climbG3, climb4, pure_bind, bind_pure, bind_assoc]
  rfl

private theorem round_11_eq (d : HMsgDecoded) (sig : Sig) :
    roundProgram d sig 11 zeroNodeC = climbG3 (tree d) (owner d 11) d.edge11.val (rlDigit d.rkL) sig.bgsL := by
  have hg : guarded (11 : Fin 12) = true := rfl
  have hd : depth (11 : Fin 12) = 3 := rfl
  simp only [roundProgram, guardProgram, hg, hd, Bool.false_eq_true, if_false, if_true,
    climb, climbGL4, climbG4, climbG3, climb4, pure_bind, bind_pure, bind_assoc]
  rfl

theorem verify_eq (d : HMsgDecoded) (sig : Sig) :
    VerifyBgsIdeal.verify d sig.toBgsSig =
      (rounds d sig 12 zeroNodeC >>= VerifyBgsIdeal.top (tree d) d.uInit sig.uPath0 sig.uPath) := by
  have hzero (c : NodeC) : rounds d sig 0 c = pure c := rfl
  have h0 (c : NodeC) : rounds d sig 1 c = (roundProgram d sig 0 c >>= rounds d sig 0) := rfl
  have h1 (c : NodeC) : rounds d sig 2 c = (roundProgram d sig 1 c >>= rounds d sig 1) := rfl
  have h2 (c : NodeC) : rounds d sig 3 c = (roundProgram d sig 2 c >>= rounds d sig 2) := rfl
  have h3 (c : NodeC) : rounds d sig 4 c = (roundProgram d sig 3 c >>= rounds d sig 3) := rfl
  have h4 (c : NodeC) : rounds d sig 5 c = (roundProgram d sig 4 c >>= rounds d sig 4) := rfl
  have h5 (c : NodeC) : rounds d sig 6 c = (roundProgram d sig 5 c >>= rounds d sig 5) := rfl
  have h6 (c : NodeC) : rounds d sig 7 c = (roundProgram d sig 6 c >>= rounds d sig 6) := rfl
  have h7 (c : NodeC) : rounds d sig 8 c = (roundProgram d sig 7 c >>= rounds d sig 7) := rfl
  have h8 (c : NodeC) : rounds d sig 9 c = (roundProgram d sig 8 c >>= rounds d sig 8) := rfl
  have h9 (c : NodeC) : rounds d sig 10 c = (roundProgram d sig 9 c >>= rounds d sig 9) := rfl
  have h10 (c : NodeC) : rounds d sig 11 c = (roundProgram d sig 10 c >>= rounds d sig 10) := rfl
  have h11 (c : NodeC) : rounds d sig 12 c = (roundProgram d sig 11 c >>= rounds d sig 11) := rfl
  simp only [VerifyBgsIdeal.verify, follow, remainingRounds, hzero,
    h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0, round_11_eq, round_10_eq,
    round_9_eq, round_8_eq, round_7_eq, round_6_eq, round_5_eq, round_4_eq, round_3_eq,
    round_2_eq, round_1_eq, round_0_eq, bind_assoc, bind_pure, pure_bind]

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsModel
