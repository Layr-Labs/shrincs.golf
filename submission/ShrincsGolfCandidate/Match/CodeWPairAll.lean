import ShrincsGolfCandidate.Match.CodeWTR
import ShrincsGolfCandidate.Match.CodeWQ2
import ShrincsGolfCandidate.Match.CodeWQ9
import ShrincsGolfCandidate.Match.CodeWQ13
import ShrincsGolfCandidate.Match.CodeWQ16
import ShrincsGolfCandidate.Match.CodeWQ18
import ShrincsGolfCandidate.Match.CodeWQ20
import ShrincsGolfCandidate.Match.CodeWQ21a
import ShrincsGolfCandidate.Match.CodeWQ21c
import ShrincsGolfCandidate.Match.CodeWQ22a
import ShrincsGolfCandidate.Match.CodeWQ22c
import ShrincsGolfCandidate.Match.CodeWQ23a
import ShrincsGolfCandidate.Match.CodeWQ23c
import ShrincsGolfCandidate.Match.CodeWQ24a
import ShrincsGolfCandidate.Match.CodeWQ24c
import ShrincsGolfCandidate.Match.CodeWQ25a
import ShrincsGolfCandidate.Match.CodeWQ25b
import ShrincsGolfCandidate.Match.CodeWQ25c
import ShrincsGolfCandidate.Match.CodeWQ25d
import ShrincsGolfCandidate.Match.CodeWQ25e
import ShrincsGolfCandidate.Match.CodeWQ26a
import ShrincsGolfCandidate.Match.CodeWQ26b
import ShrincsGolfCandidate.Match.CodeWQ26c
import ShrincsGolfCandidate.Match.CodeWQ26d
import ShrincsGolfCandidate.Match.CodeWQ26e
import ShrincsGolfCandidate.Match.CodeWQ27a
import ShrincsGolfCandidate.Match.CodeWQ27b
import ShrincsGolfCandidate.Match.CodeWQ27c
import ShrincsGolfCandidate.Match.CodeWQ27d
import ShrincsGolfCandidate.Match.CodeWQ27e
import ShrincsGolfCandidate.Match.CodeWQ28a
import ShrincsGolfCandidate.Match.CodeWQ28b
import ShrincsGolfCandidate.Match.CodeWQ28c
import ShrincsGolfCandidate.Match.CodeWQ28d
import ShrincsGolfCandidate.Match.CodeWQ28e
/-! # The pair table, weighted middle code: all loads (`CodeWPairAll.lean`) -/
namespace PWK
open PWS PWP PWV ShrincsGolfCandidate.CodeW
open P512V (L0_all Lr_ok)
theorem ld2 : Ld 2 R2.c := by
  refine ⟨⟨R2.hA, R2.hbW, R2.hbG, R2.hbX, R2.hbO, R2.hbH, R2.hbD, R2.hF1, R2.hF2, R2.hS1, R2.hS2, ?_, R2.hT, R2.hO, R2.hM, R2.hH, R2.hD, R2.hU⟩, R2.hE, R2.hV, R2.h16, R2.h32, R2.h64⟩
  exact fun s hs => ⟨0, 3, by omega, by omega, R2.hd0⟩
theorem ld3 : Ld 3 R3.c := by
  refine ⟨⟨R3.hA, R3.hbW, R3.hbG, R3.hbX, R3.hbO, R3.hbH, R3.hbD, R3.hF1, R3.hF2, R3.hS1, R3.hS2, ?_, R3.hT, R3.hO, R3.hM, R3.hH, R3.hD, R3.hU⟩, R3.hE, R3.hV, R3.h16, R3.h32, R3.h64⟩
  exact fun s hs => ⟨0, 4, by omega, by omega, R3.hd0⟩
theorem ld4 : Ld 4 R4.c := by
  refine ⟨⟨R4.hA, R4.hbW, R4.hbG, R4.hbX, R4.hbO, R4.hbH, R4.hbD, R4.hF1, R4.hF2, R4.hS1, R4.hS2, ?_, R4.hT, R4.hO, R4.hM, R4.hH, R4.hD, R4.hU⟩, R4.hE, R4.hV, R4.h16, R4.h32, R4.h64⟩
  exact fun s hs => ⟨0, 5, by omega, by omega, R4.hd0⟩
theorem ld5 : Ld 5 R5.c := by
  refine ⟨⟨R5.hA, R5.hbW, R5.hbG, R5.hbX, R5.hbO, R5.hbH, R5.hbD, R5.hF1, R5.hF2, R5.hS1, R5.hS2, ?_, R5.hT, R5.hO, R5.hM, R5.hH, R5.hD, R5.hU⟩, R5.hE, R5.hV, R5.h16, R5.h32, R5.h64⟩
  exact fun s hs => ⟨0, 6, by omega, by omega, R5.hd0⟩
theorem ld6 : Ld 6 R6.c := by
  refine ⟨⟨R6.hA, R6.hbW, R6.hbG, R6.hbX, R6.hbO, R6.hbH, R6.hbD, R6.hF1, R6.hF2, R6.hS1, R6.hS2, ?_, R6.hT, R6.hO, R6.hM, R6.hH, R6.hD, R6.hU⟩, R6.hE, R6.hV, R6.h16, R6.h32, R6.h64⟩
  exact fun s hs => ⟨0, 7, by omega, by omega, R6.hd0⟩
theorem ld7 : Ld 7 R7.c := by
  refine ⟨⟨R7.hA, R7.hbW, R7.hbG, R7.hbX, R7.hbO, R7.hbH, R7.hbD, R7.hF1, R7.hF2, R7.hS1, R7.hS2, ?_, R7.hT, R7.hO, R7.hM, R7.hH, R7.hD, R7.hU⟩, R7.hE, R7.hV, R7.h16, R7.h32, R7.h64⟩
  exact fun s hs => ⟨0, 8, by omega, by omega, R7.hd0⟩
theorem ld8 : Ld 8 R8.c := by
  refine ⟨⟨R8.hA, R8.hbW, R8.hbG, R8.hbX, R8.hbO, R8.hbH, R8.hbD, R8.hF1, R8.hF2, R8.hS1, R8.hS2, ?_, R8.hT, R8.hO, R8.hM, R8.hH, R8.hD, R8.hU⟩, R8.hE, R8.hV, R8.h16, R8.h32, R8.h64⟩
  exact fun s hs => ⟨0, 9, by omega, by omega, R8.hd0⟩
theorem ld9 : Ld 9 R9.c := by
  refine ⟨⟨R9.hA, R9.hbW, R9.hbG, R9.hbX, R9.hbO, R9.hbH, R9.hbD, R9.hF1, R9.hF2, R9.hS1, R9.hS2, ?_, R9.hT, R9.hO, R9.hM, R9.hH, R9.hD, R9.hU⟩, R9.hE, R9.hV, R9.h16, R9.h32, R9.h64⟩
  exact fun s hs => ⟨0, 10, by omega, by omega, R9.hd0⟩
theorem ld10 : Ld 10 R10.c := by
  refine ⟨⟨R10.hA, R10.hbW, R10.hbG, R10.hbX, R10.hbO, R10.hbH, R10.hbD, R10.hF1, R10.hF2, R10.hS1, R10.hS2, ?_, R10.hT, R10.hO, R10.hM, R10.hH, R10.hD, R10.hU⟩, R10.hE, R10.hV, R10.h16, R10.h32, R10.h64⟩
  exact fun s hs => ⟨0, 11, by omega, by omega, R10.hd0⟩
theorem ld11 : Ld 11 R11.c := by
  refine ⟨⟨R11.hA, R11.hbW, R11.hbG, R11.hbX, R11.hbO, R11.hbH, R11.hbD, R11.hF1, R11.hF2, R11.hS1, R11.hS2, ?_, R11.hT, R11.hO, R11.hM, R11.hH, R11.hD, R11.hU⟩, R11.hE, R11.hV, R11.h16, R11.h32, R11.h64⟩
  exact fun s hs => ⟨0, 12, by omega, by omega, R11.hd0⟩
theorem ld12 : Ld 12 R12.c := by
  refine ⟨⟨R12.hA, R12.hbW, R12.hbG, R12.hbX, R12.hbO, R12.hbH, R12.hbD, R12.hF1, R12.hF2, R12.hS1, R12.hS2, ?_, R12.hT, R12.hO, R12.hM, R12.hH, R12.hD, R12.hU⟩, R12.hE, R12.hV, R12.h16, R12.h32, R12.h64⟩
  exact fun s hs => ⟨0, 13, by omega, by omega, R12.hd0⟩
theorem ld13 : Ld 13 R13.c := by
  refine ⟨⟨R13.hA, R13.hbW, R13.hbG, R13.hbX, R13.hbO, R13.hbH, R13.hbD, R13.hF1, R13.hF2, R13.hS1, R13.hS2, ?_, R13.hT, R13.hO, R13.hM, R13.hH, R13.hD, R13.hU⟩, R13.hE, R13.hV, R13.h16, R13.h32, R13.h64⟩
  exact fun s hs => ⟨0, 14, by omega, by omega, R13.hd0⟩
theorem ld14 : Ld 14 R14.c := by
  refine ⟨⟨R14.hA, R14.hbW, R14.hbG, R14.hbX, R14.hbO, R14.hbH, R14.hbD, R14.hF1, R14.hF2, R14.hS1, R14.hS2, ?_, R14.hT, R14.hO, R14.hM, R14.hH, R14.hD, R14.hU⟩, R14.hE, R14.hV, R14.h16, R14.h32, R14.h64⟩
  exact fun s hs => ⟨0, 15, by omega, by omega, R14.hd0⟩
theorem ld15 : Ld 15 R15.c := by
  refine ⟨⟨R15.hA, R15.hbW, R15.hbG, R15.hbX, R15.hbO, R15.hbH, R15.hbD, R15.hF1, R15.hF2, R15.hS1, R15.hS2, ?_, R15.hT, R15.hO, R15.hM, R15.hH, R15.hD, R15.hU⟩, R15.hE, R15.hV, R15.h16, R15.h32, R15.h64⟩
  exact fun s hs => ⟨0, 16, by omega, by omega, R15.hd0⟩
theorem ld16 : Ld 16 R16.c := by
  refine ⟨⟨R16.hA, R16.hbW, R16.hbG, R16.hbX, R16.hbO, R16.hbH, R16.hbD, R16.hF1, R16.hF2, R16.hS1, R16.hS2, ?_, R16.hT, R16.hO, R16.hM, R16.hH, R16.hD, R16.hU⟩, R16.hE, R16.hV, R16.h16, R16.h32, R16.h64⟩
  exact fun s hs => ⟨0, 17, by omega, by omega, R16.hd0⟩
theorem ld17 : Ld 17 R17.c := by
  refine ⟨⟨R17.hA, R17.hbW, R17.hbG, R17.hbX, R17.hbO, R17.hbH, R17.hbD, R17.hF1, R17.hF2, R17.hS1, R17.hS2, ?_, R17.hT, R17.hO, R17.hM, R17.hH, R17.hD, R17.hU⟩, R17.hE, R17.hV, R17.h16, R17.h32, R17.h64⟩
  exact fun s hs => ⟨0, 18, by omega, by omega, R17.hd0⟩
theorem ld18 : Ld 18 R18.c := by
  refine ⟨⟨R18.hA, R18.hbW, R18.hbG, R18.hbX, R18.hbO, R18.hbH, R18.hbD, R18.hF1, R18.hF2, R18.hS1, R18.hS2, ?_, R18.hT, R18.hO, R18.hM, R18.hH, R18.hD, R18.hU⟩, R18.hE, R18.hV, R18.h16, R18.h32, R18.h64⟩
  exact fun s hs => ⟨0, 19, by omega, by omega, R18.hd0⟩
theorem ld19 : Ld 19 R19.c := by
  refine ⟨⟨R19.hA, R19.hbW, R19.hbG, R19.hbX, R19.hbO, R19.hbH, R19.hbD, R19.hF1, R19.hF2, R19.hS1, R19.hS2, ?_, R19.hT, R19.hO, R19.hM, R19.hH, R19.hD, R19.hU⟩, R19.hE, R19.hV, R19.h16, R19.h32, R19.h64⟩
  exact fun s hs => ⟨0, 20, by omega, by omega, R19.hd0⟩
theorem ld20 : Ld 20 R20.c := by
  refine ⟨⟨R20.hA, R20.hbW, R20.hbG, R20.hbX, R20.hbO, R20.hbH, R20.hbD, R20.hF1, R20.hF2, R20.hS1, R20.hS2, ?_, R20.hT, R20.hO, R20.hM, R20.hH, R20.hD, R20.hU⟩, R20.hE, R20.hV, R20.h16, R20.h32, R20.h64⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, R20.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, R20.hd11⟩ else if h16 : s < 21 then ⟨16, 5, by omega, by omega, R20.hd16⟩ else ⟨21, 0, by omega, by omega, R20.hd21⟩
theorem ld21 : Ld 21 R21.c := by
  refine ⟨⟨R21.hA, R21.hbW, R21.hbG, R21.hbX, R21.hbO, R21.hbH, R21.hbD, R21.hF1, R21.hF2, R21.hS1, R21.hS2, ?_, R21.hT, R21.hO, R21.hM, R21.hH, R21.hD, R21.hU⟩, R21.hE, R21.hV, R21.h16, R21.h32, R21.h64⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, R21.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, R21.hd11⟩ else if h16 : s < 21 then ⟨16, 5, by omega, by omega, R21.hd16⟩ else ⟨21, 1, by omega, by omega, R21.hd21⟩
theorem ld22 : Ld 22 R22.c := by
  refine ⟨⟨R22.hA, R22.hbW, R22.hbG, R22.hbX, R22.hbO, R22.hbH, R22.hbD, R22.hF1, R22.hF2, R22.hS1, R22.hS2, ?_, R22.hT, R22.hO, R22.hM, R22.hH, R22.hD, R22.hU⟩, R22.hE, R22.hV, R22.h16, R22.h32, R22.h64⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, R22.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, R22.hd11⟩ else if h16 : s < 21 then ⟨16, 5, by omega, by omega, R22.hd16⟩ else ⟨21, 2, by omega, by omega, R22.hd21⟩
theorem ld23 : Ld 23 R23.c := by
  refine ⟨⟨R23.hA, R23.hbW, R23.hbG, R23.hbX, R23.hbO, R23.hbH, R23.hbD, R23.hF1, R23.hF2, R23.hS1, R23.hS2, ?_, R23.hT, R23.hO, R23.hM, R23.hH, R23.hD, R23.hU⟩, R23.hE, R23.hV, R23.h16, R23.h32, R23.h64⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, R23.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, R23.hd11⟩ else if h16 : s < 21 then ⟨16, 5, by omega, by omega, R23.hd16⟩ else ⟨21, 3, by omega, by omega, R23.hd21⟩
theorem ld24 : Ld 24 R24.c := by
  refine ⟨⟨R24.hA, R24.hbW, R24.hbG, R24.hbX, R24.hbO, R24.hbH, R24.hbD, R24.hF1, R24.hF2, R24.hS1, R24.hS2, ?_, R24.hT, R24.hO, R24.hM, R24.hH, R24.hD, R24.hU⟩, R24.hE, R24.hV, R24.h16, R24.h32, R24.h64⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, R24.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, R24.hd11⟩ else if h16 : s < 21 then ⟨16, 5, by omega, by omega, R24.hd16⟩ else ⟨21, 4, by omega, by omega, R24.hd21⟩
theorem ld25 : Ld 25 R25.c := by
  refine ⟨⟨R25.hA, R25.hbW, R25.hbG, R25.hbX, R25.hbO, R25.hbH, R25.hbD, R25.hF1, R25.hF2, R25.hS1, R25.hS2, ?_, R25.hT, R25.hO, R25.hM, R25.hH, R25.hD, R25.hU⟩, R25.hE, R25.hV, R25.h16, R25.h32, R25.h64⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, R25.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, R25.hd11⟩ else if h16 : s < 21 then ⟨16, 5, by omega, by omega, R25.hd16⟩ else ⟨21, 5, by omega, by omega, R25.hd21⟩
theorem ld26 : Ld 26 R26.c := by
  refine ⟨⟨R26.hA, R26.hbW, R26.hbG, R26.hbX, R26.hbO, R26.hbH, R26.hbD, R26.hF1, R26.hF2, R26.hS1, R26.hS2, ?_, R26.hT, R26.hO, R26.hM, R26.hH, R26.hD, R26.hU⟩, R26.hE, R26.hV, R26.h16, R26.h32, R26.h64⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, R26.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, R26.hd11⟩ else if h16 : s < 21 then ⟨16, 5, by omega, by omega, R26.hd16⟩ else ⟨21, 6, by omega, by omega, R26.hd21⟩
theorem ld27 : Ld 27 R27.c := by
  refine ⟨⟨R27.hA, R27.hbW, R27.hbG, R27.hbX, R27.hbO, R27.hbH, R27.hbD, R27.hF1, R27.hF2, R27.hS1, R27.hS2, ?_, R27.hT, R27.hO, R27.hM, R27.hH, R27.hD, R27.hU⟩, R27.hE, R27.hV, R27.h16, R27.h32, R27.h64⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, R27.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, R27.hd11⟩ else if h16 : s < 21 then ⟨16, 5, by omega, by omega, R27.hd16⟩ else ⟨21, 7, by omega, by omega, R27.hd21⟩
theorem ld28 : Ld 28 R28.c := by
  refine ⟨⟨R28.hA, R28.hbW, R28.hbG, R28.hbX, R28.hbO, R28.hbH, R28.hbD, R28.hF1, R28.hF2, R28.hS1, R28.hS2, ?_, R28.hT, R28.hO, R28.hM, R28.hH, R28.hD, R28.hU⟩, R28.hE, R28.hV, R28.h16, R28.h32, R28.h64⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, R28.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, R28.hd11⟩ else if h16 : s < 21 then ⟨16, 5, by omega, by omega, R28.hd16⟩ else ⟨21, 8, by omega, by omega, R28.hd21⟩
theorem ld_all {q : ℕ} (h2 : 2 ≤ q) (hq : q ≤ 28) : ∃ c, Ld q c := by
  interval_cases q
  exacts [⟨_, ld2⟩, ⟨_, ld3⟩, ⟨_, ld4⟩, ⟨_, ld5⟩, ⟨_, ld6⟩, ⟨_, ld7⟩, ⟨_, ld8⟩, ⟨_, ld9⟩, ⟨_, ld10⟩, ⟨_, ld11⟩, ⟨_, ld12⟩, ⟨_, ld13⟩, ⟨_, ld14⟩, ⟨_, ld15⟩, ⟨_, ld16⟩, ⟨_, ld17⟩, ⟨_, ld18⟩, ⟨_, ld19⟩, ⟨_, ld20⟩, ⟨_, ld21⟩, ⟨_, ld22⟩, ⟨_, ld23⟩, ⟨_, ld24⟩, ⟨_, ld25⟩, ⟨_, ld26⟩, ⟨_, ld27⟩, ⟨_, ld28⟩]
/-- **The pair table.** -/
theorem table_pair_all : (∀ q ≤ 28, PairLe 16 q (Sheet.at2 Sheet.Pu 0 q / 2 ^ 320)) ∧ (∀ q ≤ 28, PairLe 32 q (Sheet.at2 Sheet.Pu 1 q / 2 ^ 320)) ∧ ∀ q ≤ 28, PairLe 64 q (Sheet.at2 Sheet.Pu 2 q / 2 ^ 320) :=
  table_pair_of Lr_ok L0_all (fun _ h2 hq => (cert_ok hq (ld_all h2 hq).choose_spec).1) (fun _ h2 hq => (cert_ok hq (ld_all h2 hq).choose_spec).2.1) fun _ h2 hq => (cert_ok hq (ld_all h2 hq).choose_spec).2.2
end PWK
