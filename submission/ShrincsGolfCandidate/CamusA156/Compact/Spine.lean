-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Transport

/-! Cut the reference listing at repeated library components. The short control
    words between pieces are derived from the original lengths and branch rules. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace A156.Shrink.Witness
open A156.Sign

def chunk00 := Orchard.makeTop ++ Setup.loop
def chunk01 := Root.firstFill
def chunk02 := debit 4 ++ [Fill.absent.code, jump 42967]
def chunk03 := Batch.branch (Batch.all 8)
def chunk04 :=
  Publish.publish false ++ Archive.nextPair ++ [jump 43] ++ Pull.pop ++ Upper.handle ++
    debit 4 ++ [Scan.available.code, jump 129559] ++ Scan.kickoff ++ debit 4 ++
    Scan.restore.reserve 110 ++ Scan.loop ++ debit 4 ++ [Scan.selected.code, jump 129338] ++
    Scan.save.reserve 18 ++ Close.initializeCode ++ debit 4 ++ Dispatch.save.reserve 8 ++
    debit 4 ++ [Dispatch.atZero.code, jump 20871]
def chunk05 := Turn.build 0
private def dispatchRest (first second third : Code) : Code :=
  [jump 7569] ++ debit 4 ++ [Dispatch.atOne.code, jump 2817] ++ first ++
    [jump 4746] ++ debit 4 ++ [Dispatch.atTwo.code, jump 2856] ++ second ++
    [jump 1884] ++ third ++ Entry.header ++ Setup.loop ++ debit 4 ++
    Root.modeRead.reserve 3 ++ debit 4 ++ [Root.normal.code, jump 57989]
def chunk06 := dispatchRest (Turn.build 1) (Turn.build 2) (Turn.build 3)
def chunk08 :=
  debit 4 ++ [Fill.absent.code, jump 42981] ++ debit 4 ++ [Root.clean.code, jump 42967]
def chunk10 :=
  Publish.publish true ++ Archive.nextPair ++ [jump 7] ++ Root.rejected.reserve 3 ++
    [jump 43] ++ Pull.pop ++ [jump 52] ++ Archive.nextPair ++ Hunt.visit ++
    [Hunt.halt.code, jump (-58511)] ++ Hunt.confirm ++ Dispatch.loadIndex.reserve 8 ++
    Dispatch.back ++ [Dispatch.stop.code, jump (-88102)] ++ debit 4 ++
    [Close.win.code, jump 40966] ++ Crown.code
def chunk11 := Slice.program
def chunk12 := [jump 1] ++ Scan.conclude ++ [jump 1, Scan.finished.code, jump (-129519), jump 1]

theorem batchLength : (Batch.branch (Batch.all 8)).length = 42583 := by
  have h (x : Code) (hx : x.length = 42541) : (Batch.branch x).length = 42583 := by
    rw [Batch.branch, List.length_append, Batch.repeat_length, List.length_append, hx,
      Batch.move_valid.2]
    rfl
  exact h (Batch.all 8) (Batch.length_all 8)

def reference := chunk00 ++ chunk01 ++ chunk02 ++ chunk03 ++ chunk04 ++ chunk05 ++
  chunk06 ++ chunk01 ++ chunk08 ++ chunk03 ++ chunk10 ++ chunk11 ++ chunk12

/-- Hold the large subprograms as parameters when aligning the control words.
This keeps the listing proof independent of their implementations. -/
private def structured (f b z sl first second third : Code) : Code :=
  let replace := fun flag => (b ++ Publish.publish flag) ++ Archive.nextPair
  let start := fun fallback => f ++ A156.Sign.fork Fill.absent fallback Pull.pop
  let initial := Orchard.makeTop ++ ((Setup.loop ++ start (replace false)) ++ Upper.handle)
  let resume := A156.Sign.fork Root.clean (replace true) (Root.rejected.reserve 3)
  let advance := Root.modeRead.reserve 3 ++ A156.Sign.fork Root.normal (start resume) Archive.nextPair
  let hunt := (Setup.loop ++ cycle Hunt.halt (advance ++ Hunt.visit)) ++ Hunt.confirm
  let tail := A156.Sign.fork Dispatch.atTwo second third
  let mux := A156.Sign.fork Dispatch.atZero z (A156.Sign.fork Dispatch.atOne first tail)
  let front := ((Dispatch.save.reserve 8 ++ mux) ++ (Entry.header ++ hunt)) ++ Dispatch.loadIndex.reserve 8
  let rounds := cycle Dispatch.stop (front ++ Dispatch.back)
  let task := Close.initializeCode ++ (rounds ++ A156.Sign.fork Close.win (Crown.code ++ sl) [])
  let attempt := (Scan.save.reserve 18 ++ task) ++ Scan.conclude
  let iteration := (Scan.restore.reserve 110 ++ Scan.loop) ++ A156.Sign.fork Scan.selected attempt []
  initial ++ A156.Sign.fork Scan.available (Scan.kickoff ++ cycle Scan.finished iteration) []

private theorem align (f b z sl first second third : Code)
    (hf : f.length = 14958) (hb : b.length = 42583)
    (hz : z.length = 20869) (hs : sl.length = 39158)
    (h1 : first.length = 2815) (h2 : second.length = 2854) (h3 : third.length = 1883) :
    chunk00 ++ f ++ chunk02 ++ b ++ chunk04 ++ z ++ dispatchRest first second third ++ f ++ chunk08 ++
      b ++ chunk10 ++ sl ++ chunk12 = structured f b z sl first second third := by
  have lens :
      (Publish.publish false).length = 331 ∧ (Publish.publish true).length = 331 ∧
      (debit 4).length = 5 ∧ Scan.kickoff.length = 37 ∧
      (Scan.restore.reserve 110).length = 103 ∧ Scan.loop.length = 66 ∧
      (Scan.save.reserve 18).length = 21 ∧ Close.initializeCode.length = 185 ∧
      (Dispatch.save.reserve 8).length = 11 ∧ Entry.header.length = 167 ∧
      Setup.loop.length = 100 ∧ (Root.modeRead.reserve 3).length = 6 ∧
      (Root.rejected.reserve 3).length = 6 ∧ Hunt.visit.length = 453 ∧
      Hunt.confirm.length = 55 ∧ (Dispatch.loadIndex.reserve 8).length = 11 ∧
      Crown.code.length = 1806 ∧ Scan.conclude.length = 55 := by decide +kernel
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,b1,b2,b3,b4,b5,b6,b7,b8,b9⟩ := lens
  simp only [structured, chunk00, chunk02, chunk04, dispatchRest, chunk08, chunk10, chunk12,
    A156.Sign.fork, select, cycle, untilTrue, List.length_append, List.length_cons,
    List.length_nil, List.cons_append, List.nil_append, List.append_assoc,
    hf, hb, hz, hs, Root.lengths.2, Pull.valid.2,
    h1, h2, h3, Dispatch.back_length,
    a1,a2,a3,a4,a5,a6,a7,a8,a9,b1,b2,b3,b4,b5,b6,b7,b8,b9]
  rfl

theorem reference_eq : program reference = Boot.allCode Close.task := by
  rw [Boot.allCode]
  apply congrArg program
  exact align Root.firstFill (Batch.branch (Batch.all 8)) (Turn.build 0) Slice.program
    (Turn.build 1) (Turn.build 2) (Turn.build 3)
    Root.lengths.1 batchLength Dispatch.build_zero Close.encoder_length
    Dispatch.others.1 Dispatch.others.2.1 Dispatch.others.2.2

end A156.Shrink.Witness
