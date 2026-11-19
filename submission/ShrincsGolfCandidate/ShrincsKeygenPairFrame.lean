import ShrincsGolfCandidate.ShrincsKeygenPairHelper
import ShrincsGolfCandidate.ShrincsWordAssembly
import ShrincsGolfCandidate.ShrincsRelocatedReads
/-! Symbolic parent-hash words at every key-generation tree height. -/
namespace ShrincsGolfCandidate.ShrincsKeygenPairFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenPairHelper (stack frame)
open ShrincsRelocatedReads
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def low32 (w : Word) : Word := (w.setWidth 32).signExtend 64
def high32 (w : Word) : Word := ((w >>> 32).setWidth 32).signExtend 64

def packedAddress (s : MachineState) : Bytes 10 :=
  (high32 (s.getMem 16771360#64) >>> 15).setWidth 8 ++
  (high32 (s.getMem 16771360#64) >>> 7).setWidth 8 ++
  (((s.getMem 16771336#64).setWidth 32).setWidth 64 |||
    (s.getMem 16771344#64 <<< 3) |||
    (low32 (s.getMem 16771352#64) <<< 39) |||
    (high32 (s.getMem 16771352#64) <<< 42) |||
    (low32 (s.getMem 16771360#64) <<< 51) |||
    (high32 (s.getMem 16771360#64) <<< 57))

def payload (s : MachineState) : Bytes 32 :=
  s.getMem 16770784#64 ++ s.getMem 16770776#64 ++
    s.getMem 16770768#64 ++ s.getMem 16770760#64

def baseQuery (s : MachineState) : Query :=
  ShrincsOracleWire.encode (n := 58) 0
    (payload s ++ packedAddress s ++ 0x2f2e2d2c2b2a29282726252423222120#128)

def pairQuery (height : Fin 9) (s : MachineState) : Query :=
  baseQuery (shifted s (BitVec.ofNat 64 (720*height.val)))

shrincs_expr word0_0 :=
  ((readMem {} ⟨none, 16770072⟩ (frame ⟨0, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word0_1 :=
  ((readMem {} ⟨none, 16770080⟩ (frame ⟨0, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word0_2 :=
  ((readMem {} ⟨none, 16770088⟩ (frame ⟨0, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word0_3 :=
  ((readMem {} ⟨none, 16770096⟩ (frame ⟨0, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word0_4 :=
  ((readMem {} ⟨none, 16770104⟩ (frame ⟨0, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word0_5 :=
  ((readMem {} ⟨none, 16770112⟩ (frame ⟨0, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word0_6 :=
  ((readMem {} ⟨none, 16770120⟩ (frame ⟨0, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word0_7 :=
  ((readMem {} ⟨none, 16770128⟩ (frame ⟨0, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word1_0 :=
  ((readMem {} ⟨none, 16770792⟩ (frame ⟨1, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word1_1 :=
  ((readMem {} ⟨none, 16770800⟩ (frame ⟨1, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word1_2 :=
  ((readMem {} ⟨none, 16770808⟩ (frame ⟨1, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word1_3 :=
  ((readMem {} ⟨none, 16770816⟩ (frame ⟨1, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word1_4 :=
  ((readMem {} ⟨none, 16770824⟩ (frame ⟨1, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word1_5 :=
  ((readMem {} ⟨none, 16770832⟩ (frame ⟨1, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word1_6 :=
  ((readMem {} ⟨none, 16770840⟩ (frame ⟨1, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word1_7 :=
  ((readMem {} ⟨none, 16770848⟩ (frame ⟨1, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word2_0 :=
  ((readMem {} ⟨none, 16771512⟩ (frame ⟨2, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word2_1 :=
  ((readMem {} ⟨none, 16771520⟩ (frame ⟨2, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word2_2 :=
  ((readMem {} ⟨none, 16771528⟩ (frame ⟨2, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word2_3 :=
  ((readMem {} ⟨none, 16771536⟩ (frame ⟨2, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word2_4 :=
  ((readMem {} ⟨none, 16771544⟩ (frame ⟨2, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word2_5 :=
  ((readMem {} ⟨none, 16771552⟩ (frame ⟨2, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word2_6 :=
  ((readMem {} ⟨none, 16771560⟩ (frame ⟨2, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word2_7 :=
  ((readMem {} ⟨none, 16771568⟩ (frame ⟨2, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word3_0 :=
  ((readMem {} ⟨none, 16772232⟩ (frame ⟨3, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word3_1 :=
  ((readMem {} ⟨none, 16772240⟩ (frame ⟨3, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word3_2 :=
  ((readMem {} ⟨none, 16772248⟩ (frame ⟨3, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word3_3 :=
  ((readMem {} ⟨none, 16772256⟩ (frame ⟨3, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word3_4 :=
  ((readMem {} ⟨none, 16772264⟩ (frame ⟨3, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word3_5 :=
  ((readMem {} ⟨none, 16772272⟩ (frame ⟨3, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word3_6 :=
  ((readMem {} ⟨none, 16772280⟩ (frame ⟨3, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word3_7 :=
  ((readMem {} ⟨none, 16772288⟩ (frame ⟨3, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word4_0 :=
  ((readMem {} ⟨none, 16772952⟩ (frame ⟨4, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word4_1 :=
  ((readMem {} ⟨none, 16772960⟩ (frame ⟨4, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word4_2 :=
  ((readMem {} ⟨none, 16772968⟩ (frame ⟨4, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word4_3 :=
  ((readMem {} ⟨none, 16772976⟩ (frame ⟨4, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word4_4 :=
  ((readMem {} ⟨none, 16772984⟩ (frame ⟨4, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word4_5 :=
  ((readMem {} ⟨none, 16772992⟩ (frame ⟨4, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word4_6 :=
  ((readMem {} ⟨none, 16773000⟩ (frame ⟨4, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word4_7 :=
  ((readMem {} ⟨none, 16773008⟩ (frame ⟨4, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word5_0 :=
  ((readMem {} ⟨none, 16773672⟩ (frame ⟨5, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word5_1 :=
  ((readMem {} ⟨none, 16773680⟩ (frame ⟨5, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word5_2 :=
  ((readMem {} ⟨none, 16773688⟩ (frame ⟨5, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word5_3 :=
  ((readMem {} ⟨none, 16773696⟩ (frame ⟨5, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word5_4 :=
  ((readMem {} ⟨none, 16773704⟩ (frame ⟨5, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word5_5 :=
  ((readMem {} ⟨none, 16773712⟩ (frame ⟨5, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word5_6 :=
  ((readMem {} ⟨none, 16773720⟩ (frame ⟨5, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word5_7 :=
  ((readMem {} ⟨none, 16773728⟩ (frame ⟨5, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word6_0 :=
  ((readMem {} ⟨none, 16774392⟩ (frame ⟨6, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word6_1 :=
  ((readMem {} ⟨none, 16774400⟩ (frame ⟨6, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word6_2 :=
  ((readMem {} ⟨none, 16774408⟩ (frame ⟨6, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word6_3 :=
  ((readMem {} ⟨none, 16774416⟩ (frame ⟨6, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word6_4 :=
  ((readMem {} ⟨none, 16774424⟩ (frame ⟨6, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word6_5 :=
  ((readMem {} ⟨none, 16774432⟩ (frame ⟨6, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word6_6 :=
  ((readMem {} ⟨none, 16774440⟩ (frame ⟨6, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word6_7 :=
  ((readMem {} ⟨none, 16774448⟩ (frame ⟨6, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word7_0 :=
  ((readMem {} ⟨none, 16775112⟩ (frame ⟨7, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word7_1 :=
  ((readMem {} ⟨none, 16775120⟩ (frame ⟨7, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word7_2 :=
  ((readMem {} ⟨none, 16775128⟩ (frame ⟨7, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word7_3 :=
  ((readMem {} ⟨none, 16775136⟩ (frame ⟨7, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word7_4 :=
  ((readMem {} ⟨none, 16775144⟩ (frame ⟨7, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word7_5 :=
  ((readMem {} ⟨none, 16775152⟩ (frame ⟨7, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word7_6 :=
  ((readMem {} ⟨none, 16775160⟩ (frame ⟨7, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word7_7 :=
  ((readMem {} ⟨none, 16775168⟩ (frame ⟨7, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word8_0 :=
  ((readMem {} ⟨none, 16775832⟩ (frame ⟨8, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word8_1 :=
  ((readMem {} ⟨none, 16775840⟩ (frame ⟨8, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word8_2 :=
  ((readMem {} ⟨none, 16775848⟩ (frame ⟨8, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word8_3 :=
  ((readMem {} ⟨none, 16775856⟩ (frame ⟨8, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word8_4 :=
  ((readMem {} ⟨none, 16775864⟩ (frame ⟨8, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word8_5 :=
  ((readMem {} ⟨none, 16775872⟩ (frame ⟨8, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word8_6 :=
  ((readMem {} ⟨none, 16775880⟩ (frame ⟨8, by decide⟩).st.mem).getD (.c 0, [])).1

shrincs_expr word8_7 :=
  ((readMem {} ⟨none, 16775888⟩ (frame ⟨8, by decide⟩).st.mem).getD (.c 0, [])).1

def baseExpr (i : Fin 8) : E :=
  match i.val with
  | 0 => word0_0.res
  | 1 => word0_1.res
  | 2 => word0_2.res
  | 3 => word0_3.res
  | 4 => word0_4.res
  | 5 => word0_5.res
  | 6 => word0_6.res
  | _ => word0_7.res

def frameExpr (height : Fin 9) (i : Fin 8) : E :=
  relocate (BitVec.ofNat 64 (720*height.val)) (baseExpr i)

theorem base_constant (i : Fin 8) : constantReads (baseExpr i) = true := by
  fin_cases i <;> rfl

theorem frame_read (height : Fin 9) (i : Fin 8) :
    readMem {} ⟨none, BitVec.ofNat 64 (stack height-648+8*i.val)⟩ (frame height).st.mem =
      some (frameExpr height i, []) := by
  fin_cases height <;> fin_cases i
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word0_0
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word0_1
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word0_2
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word0_3
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word0_4
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word0_5
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word0_6
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word0_7
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word1_0
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word1_1
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word1_2
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word1_3
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word1_4
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word1_5
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word1_6
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word1_7
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word2_0
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word2_1
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word2_2
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word2_3
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word2_4
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word2_5
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word2_6
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word2_7
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word3_0
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word3_1
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word3_2
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word3_3
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word3_4
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word3_5
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word3_6
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word3_7
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word4_0
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word4_1
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word4_2
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word4_3
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word4_4
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word4_5
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word4_6
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word4_7
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word5_0
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word5_1
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word5_2
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word5_3
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word5_4
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word5_5
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word5_6
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word5_7
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word6_0
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word6_1
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word6_2
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word6_3
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word6_4
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word6_5
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word6_6
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word6_7
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word7_0
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word7_1
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word7_2
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word7_3
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word7_4
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word7_5
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word7_6
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word7_7
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word8_0
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word8_1
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word8_2
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word8_3
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word8_4
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word8_5
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word8_6
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word8_7

theorem frame_word_expr (s : MachineState) (height : Fin 9) (i : Fin 8) :
    ((frame height).toState s).getMem (BitVec.ofNat 64 (stack height-648+8*i.val)) =
      (baseExpr i).eval (shifted s (BitVec.ofNat 64 (720*height.val))) :=
  (Result.toState_getMem_of_read (frame height) s (frame_read height i) (by simp [Oblig.all])).trans
    (relocate_eval (baseExpr i) s _ (base_constant i))

end ShrincsGolfCandidate.ShrincsKeygenPairFrame
#print axioms ShrincsGolfCandidate.ShrincsKeygenPairFrame.frame_word_expr
