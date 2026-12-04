/-
M.Lib.Table. The sign and verify images embed only the count tables of the data table (from
`DATA.base + 416` on). Their first instruction jumps to an appended setup routine that sets `sp = DATA.base`
and writes the four layer entries, `TAU`, `CODEWORDS` and the digest cutoff (51 doublewords; the zero
padding doubleword at `DATA.base + 408` is left as the loader's zero) before running the original first
instruction and jumping back. `tabMem s` is the memory after that routine, run from `s`.
-/
import ShrincsGolfCandidate.BigRung.Image.Loaded

namespace ShrincsGolfCandidate.BigRung.M.Lib

open ShrincsGolf RiscvZkvm.Rv64

/-- Memory after the table setup routine (stores in reverse order: the last store is outermost). -/
def tabMem (s : MachineState) (a : Word) : Word :=
  if a = 16776688 then 33554432 else if a = 16776680 then 118119665664 else if a = 16776672 then 119008 else
  if a = 16776664 then 8388608 else if a = 16776656 then 12 else if a = 16776648 then 94 else
  if a = 16776640 then 448 else if a = 16776632 then 230 else if a = 16776624 then 4800 else
  if a = 16776616 then 30 else if a = 16776608 then 360 else if a = 16776600 then 31 else
  if a = 16776592 then 24 else if a = 16776584 then 9 else if a = 16776576 then 3 else
  if a = 16776568 then 8388608 else if a = 16776560 then 12 else if a = 16776552 then 71 else
  if a = 16776544 then 384 else if a = 16776536 then 207 else if a = 16776528 then 4272 else
  if a = 16776520 then 20 else if a = 16776512 then 414 else if a = 16776504 then 37 else
  if a = 16776496 then 23 else if a = 16776488 then 10 else if a = 16776480 then 2 else
  if a = 16776472 then 8388608 else if a = 16776464 then 12 else if a = 16776456 then 48 else
  if a = 16776448 then 384 else if a = 16776440 then 184 else if a = 16776432 then 3744 else
  if a = 16776424 then 10 else if a = 16776416 then 414 else if a = 16776408 then 37 else
  if a = 16776400 then 23 else if a = 16776392 then 10 else if a = 16776384 then 1 else
  if a = 16776376 then 8388608 else if a = 16776368 then 12 else if a = 16776360 then 25 else
  if a = 16776352 then 384 else if a = 16776344 then 161 else if a = 16776336 then 3216 else
  if a = 16776328 then 0 else if a = 16776320 then 414 else if a = 16776312 then 37 else
  if a = 16776304 then 23 else if a = 16776296 then 10 else if a = 16776288 then 0 else
  s.getMem a

/-- The setup routine writes only inside `[DATA.base, DATA.base + 416)`. -/
theorem tabMem_out (s : MachineState) (a : Word)
    (ha : a.toNat < Rv.DATA.base ∨ Rv.DATA.base + 416 ≤ a.toNat) : tabMem s a = s.getMem a := by
  have ne (c : Word) (hc : Rv.DATA.base ≤ c.toNat ∧ c.toNat < Rv.DATA.base + 416) : a ≠ c := by
    rintro rfl; omega
  simp (disch := apply ne; decide) only [tabMem, if_neg]

theorem tabMem_low (s : MachineState) (a : Word) (ha : a.toNat < Rv.DATA.base) : tabMem s a = s.getMem a :=
  tabMem_out s a (.inl ha)

/-- After the setup routine the whole table is in memory, given the embedded tail and a zero padding word. -/
theorem tabMem_loaded (s : MachineState)
    (tail : ∀ j, 52 ≤ j → j < 116 → s.getMem (BitVec.ofNat 64 (Rv.DATA.base + 8 * j)) = Image.dataDw j)
    (zero : ∀ a : Word, Rv.DATA.base ≤ a.toNat → a.toNat < Rv.DATA.base + 416 → s.getMem a = 0) :
    ∀ j < 116, tabMem s (BitVec.ofNat 64 (Rv.DATA.base + 8 * j)) = Image.dataDw j := by
  intro j hj
  rcases Nat.lt_or_ge j 51 with h | h
  · interval_cases j <;> rfl
  rcases Nat.lt_or_ge j 52 with h' | h'
  · obtain rfl : j = 51 := by omega
    rw [show tabMem s (BitVec.ofNat 64 (Rv.DATA.base + 8 * 51)) = s.getMem (BitVec.ofNat 64 (Rv.DATA.base + 8 * 51))
      from rfl, zero _ (by decide) (by decide)]
    unfold Image.dataDw; rfl
  · rw [tabMem_out _ _ (.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Rv.DATA]; omega)]; omega))]
    exact tail j h' hj

theorem tabMem_loaded' {s t : MachineState}
    (tail : ∀ j, 52 ≤ j → j < 116 → s.getMem (BitVec.ofNat 64 (Rv.DATA.base + 8 * j)) = Image.dataDw j)
    (zero : ∀ a : Word, Rv.DATA.base ≤ a.toNat → a.toNat < Rv.DATA.base + 416 → s.getMem a = 0)
    (mem : ∀ a, Rv.DATA.base ≤ a.toNat → t.getMem a = tabMem s a) : Image.Loaded t := by
  intro j hj
  rw [mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Rv.DATA]; omega)]; omega)]
  exact tabMem_loaded s tail zero j hj

end ShrincsGolfCandidate.BigRung.M.Lib

#print axioms ShrincsGolfCandidate.BigRung.M.Lib.tabMem_loaded
