import ShrincsGolfCandidate.Caps2833.KeygenCode0
import ShrincsGolfCandidate.Caps2833.KeygenCode0
import ShrincsGolfCandidate.Caps2833.SignCode0
import ShrincsGolfCandidate.Caps2833.SignCode0
import ShrincsGolfCandidate.Caps2833.SignCode0
import ShrincsGolfCandidate.Caps2833.SignCode0
import ShrincsGolfCandidate.Caps2833.SignData2
import ShrincsGolfCandidate.Caps2833.SignData26
import ShrincsGolfCandidate.Caps2833.SignData32
import ShrincsGolfCandidate.Caps2833.SignData32
import ShrincsGolfCandidate.Caps2833.SignData32
import ShrincsGolfCandidate.Caps2833.SignData7
import ShrincsGolfCandidate.Caps2833.SignData7
import ShrincsGolfCandidate.Caps2833.SignData7
import ShrincsGolfCandidate.Caps2833.SignCode0
import ShrincsGolfCandidate.Caps2833.SignCode0
import ShrincsGolfCandidate.Caps2833.SignCode0
import ShrincsGolfCandidate.Caps2833.SignData13
import ShrincsGolfCandidate.Caps2833.SignData13
import ShrincsGolfCandidate.Caps2833.SignData13
import ShrincsGolfCandidate.Caps2833.SignData13
import ShrincsGolfCandidate.Caps2833.SignData13
import ShrincsGolfCandidate.Caps2833.SignData13
import ShrincsGolfCandidate.Caps2833.SignData13
import ShrincsGolfCandidate.Caps2833.SignData2
import ShrincsGolfCandidate.Caps2833.SignData2
import ShrincsGolfCandidate.Caps2833.SignData2
import ShrincsGolfCandidate.Caps2833.SignData2
import ShrincsGolfCandidate.Caps2833.SignData2
import ShrincsGolfCandidate.Caps2833.SignData2
import ShrincsGolfCandidate.Caps2833.SignData26
import ShrincsGolfCandidate.Caps2833.SignData26
import ShrincsGolfCandidate.Caps2833.SignData26
import ShrincsGolfCandidate.Caps2833.SignData26
import ShrincsGolfCandidate.Caps2833.SignData26
import ShrincsGolfCandidate.Caps2833.SignData26
import ShrincsGolfCandidate.Caps2833.SignData32
import ShrincsGolfCandidate.Caps2833.SignData32
import ShrincsGolfCandidate.Caps2833.SignData32
import ShrincsGolfCandidate.Caps2833.SignData32
import ShrincsGolfCandidate.Caps2833.VerifyCode0
import ShrincsGolfCandidate.Caps2833.VerifyCode0
import ShrincsGolfCandidate.Caps2833.VerifyCode0
import ShrincsGolfCandidate.Caps2833.VerifyData14
import ShrincsGolfCandidate.Caps2833.VerifyData27
import ShrincsGolfCandidate.Caps2833.VerifyData33
import ShrincsGolfCandidate.Caps2833.VerifyData33
import ShrincsGolfCandidate.Caps2833.VerifyData33
import ShrincsGolfCandidate.Caps2833.VerifyData33
import ShrincsGolfCandidate.Caps2833.VerifyData8
import ShrincsGolfCandidate.Caps2833.VerifyData8
import ShrincsGolfCandidate.Caps2833.VerifyCode0
import ShrincsGolfCandidate.Caps2833.VerifyCode0
import ShrincsGolfCandidate.Caps2833.VerifyCode0
import ShrincsGolfCandidate.Caps2833.VerifyCode0
import ShrincsGolfCandidate.Caps2833.VerifyData14
import ShrincsGolfCandidate.Caps2833.VerifyData14
import ShrincsGolfCandidate.Caps2833.VerifyData14
import ShrincsGolfCandidate.Caps2833.VerifyData14
import ShrincsGolfCandidate.Caps2833.VerifyData14
import ShrincsGolfCandidate.Caps2833.VerifyData14
import ShrincsGolfCandidate.Caps2833.VerifyData20
import ShrincsGolfCandidate.Caps2833.VerifyData20
import ShrincsGolfCandidate.Caps2833.VerifyData20
import ShrincsGolfCandidate.Caps2833.VerifyData20
import ShrincsGolfCandidate.Caps2833.VerifyData20
import ShrincsGolfCandidate.Caps2833.VerifyData20
import ShrincsGolfCandidate.Caps2833.VerifyData20
import ShrincsGolfCandidate.Caps2833.VerifyData27
import ShrincsGolfCandidate.Caps2833.VerifyData27
import ShrincsGolfCandidate.Caps2833.VerifyData27
import ShrincsGolfCandidate.Caps2833.VerifyData27
import ShrincsGolfCandidate.Caps2833.VerifyData27
import ShrincsGolfCandidate.Caps2833.VerifyData27
import ShrincsGolfCandidate.Caps2833.VerifyData33
import ShrincsGolfCandidate.Caps2833.VerifyData33
import ShrincsGolfCandidate.Caps2833.VerifyData33
import Init

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833

/-- Each packed natural contains up to 256 source bytes in little-endian order. -/
def sectionWords (width count : Nat) (chunks : Array Nat) : List (BitVec width) :=
  (List.range count).map fun i =>
    .ofNat width ((chunks.getD (i / (2048 / width)) 0) >>> (width * (i % (2048 / width))))

theorem sectionWords_getElem (width count : Nat) (chunks : Array Nat) (i : Nat)
    (hi : i < (sectionWords width count chunks).length) :
    (sectionWords width count chunks)[i] =
      .ofNat width ((chunks.getD (i / (2048 / width)) 0) >>> (width * (i % (2048 / width)))) := by
  simp [sectionWords]

theorem sectionLength (width count : Nat) (chunks : Array Nat) :
    (sectionWords width count chunks).length = count := by simp [sectionWords]

/-- Record the literal equation and length while keeping unrelated defeq checks independent of section size. -/
private opaque certifiedWords (width count : Nat) (chunks : Array Nat) :
    { values : List (BitVec width) // values = sectionWords width count chunks ∧ values.length = count } :=
  ⟨sectionWords width count chunks, rfl, sectionLength width count chunks⟩


def keygenCodeChunks : Array Nat := Literals.keygenCode0

def keygenCode : List (BitVec 32) := (certifiedWords 32 814 keygenCodeChunks).1

theorem keygenCode_literal : keygenCode = sectionWords 32 814 keygenCodeChunks := (certifiedWords 32 814 keygenCodeChunks).2.1

@[simp] theorem keygenCode_length : keygenCode.length = 814 := (certifiedWords 32 814 keygenCodeChunks).2.2

def keygenDataChunks : Array Nat := Literals.keygenData0

def keygenData : List (BitVec 8) := (certifiedWords 8 960 keygenDataChunks).1

theorem keygenData_literal : keygenData = sectionWords 8 960 keygenDataChunks := (certifiedWords 8 960 keygenDataChunks).2.1

@[simp] theorem keygenData_length : keygenData.length = 960 := (certifiedWords 8 960 keygenDataChunks).2.2

attribute [irreducible] keygenCode keygenData

def signCodeChunks : Array Nat := Literals.signCode0 ++ Literals.signCode1

def signCode : List (BitVec 32) := (certifiedWords 32 3329 signCodeChunks).1

theorem signCode_literal : signCode = sectionWords 32 3329 signCodeChunks := (certifiedWords 32 3329 signCodeChunks).2.1

@[simp] theorem signCode_length : signCode.length = 3329 := (certifiedWords 32 3329 signCodeChunks).2.2

def signDataChunks : Array Nat := Literals.signData0 ++ Literals.signData1 ++ Literals.signData2 ++ Literals.signData3 ++ Literals.signData4 ++ Literals.signData5 ++ Literals.signData6 ++ Literals.signData7 ++ Literals.signData8 ++ Literals.signData9 ++ Literals.signData10 ++ Literals.signData11 ++ Literals.signData12 ++ Literals.signData13 ++ Literals.signData14 ++ Literals.signData15 ++ Literals.signData16 ++ Literals.signData17 ++ Literals.signData18 ++ Literals.signData19 ++ Literals.signData20 ++ Literals.signData21 ++ Literals.signData22 ++ Literals.signData23 ++ Literals.signData24 ++ Literals.signData25 ++ Literals.signData26 ++ Literals.signData27 ++ Literals.signData28 ++ Literals.signData29 ++ Literals.signData30 ++ Literals.signData31 ++ Literals.signData32 ++ Literals.signData33 ++ Literals.signData34 ++ Literals.signData35

def signData : List (BitVec 8) := (certifiedWords 8 439936 signDataChunks).1

theorem signData_literal : signData = sectionWords 8 439936 signDataChunks := (certifiedWords 8 439936 signDataChunks).2.1

@[simp] theorem signData_length : signData.length = 439936 := (certifiedWords 8 439936 signDataChunks).2.2

attribute [irreducible] signCode signData

def verifyCodeChunks : Array Nat := Literals.verifyCode0

def verifyCode : List (BitVec 32) := (certifiedWords 32 2376 verifyCodeChunks).1

theorem verifyCode_literal : verifyCode = sectionWords 32 2376 verifyCodeChunks := (certifiedWords 32 2376 verifyCodeChunks).2.1

@[simp] theorem verifyCode_length : verifyCode.length = 2376 := (certifiedWords 32 2376 verifyCodeChunks).2.2

def verifyDataChunks : Array Nat := Literals.verifyData0 ++ Literals.verifyData1 ++ Literals.verifyData2 ++ Literals.verifyData3 ++ Literals.verifyData4 ++ Literals.verifyData5 ++ Literals.verifyData6 ++ Literals.verifyData7 ++ Literals.verifyData8 ++ Literals.verifyData9 ++ Literals.verifyData10 ++ Literals.verifyData11 ++ Literals.verifyData12 ++ Literals.verifyData13 ++ Literals.verifyData14 ++ Literals.verifyData15 ++ Literals.verifyData16 ++ Literals.verifyData17 ++ Literals.verifyData18 ++ Literals.verifyData19 ++ Literals.verifyData20 ++ Literals.verifyData21 ++ Literals.verifyData22 ++ Literals.verifyData23 ++ Literals.verifyData24 ++ Literals.verifyData25 ++ Literals.verifyData26 ++ Literals.verifyData27 ++ Literals.verifyData28 ++ Literals.verifyData29 ++ Literals.verifyData30 ++ Literals.verifyData31 ++ Literals.verifyData32 ++ Literals.verifyData33 ++ Literals.verifyData34 ++ Literals.verifyData35

def verifyData : List (BitVec 8) := (certifiedWords 8 440000 verifyDataChunks).1

theorem verifyData_literal : verifyData = sectionWords 8 440000 verifyDataChunks := (certifiedWords 8 440000 verifyDataChunks).2.1

@[simp] theorem verifyData_length : verifyData.length = 440000 := (certifiedWords 8 440000 verifyDataChunks).2.2

attribute [irreducible] verifyCode verifyData

end ShrincsGolfCandidate.Caps2833
