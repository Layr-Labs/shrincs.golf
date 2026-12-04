/-
M.Lib.Table. The sign and verify images embed only rows 3-4 of the count table CNTB (from
`DATA.base + 800` on). Their first instruction jumps to an appended setup routine that sets `sp = DATA.base`
and writes the four layer entries, `TAU`, `CODEWORDS`, the digest cutoff, the count table CNTA
(`cnt(r, 32, e)`: rows `δ`, `1`, `e + 1`) and rows 0-2 of CNTB (`cnt(r, 16, e)`, `e ≤ 25`: `δ`, `[e < 16]`,
`min(e + 1, 31 - e)`) -- 80 doublewords; the zero doublewords are left as the loader's zeros -- before running
the original first instruction and jumping back. `tabMem s` is the memory after that routine, run from `s`.
-/
import ShrincsGolfCandidate.BigRung.Image.Loaded

namespace ShrincsGolfCandidate.BigRung.M.Lib

open ShrincsGolf RiscvZkvm.Rv64

/-- Memory after the table setup routine (stores in reverse order: the last store is outermost). -/
def tabMem (s : MachineState) (a : Word) : Word :=
  if a = 16777072 then 393223 else if a = 16777064 then 2251838469046283 else if a = 16777056 then 3377755556020239 else
  if a = 16777048 then 4503664052797453 else if a = 16776984 then 281479271743489 else if a = 16776888 then 9007332400693277 else
  if a = 16776856 then 4503664052797453 else if a = 16776824 then 281479271743489 else if a = 16776792 then 281479271743489 else
  if a = 16777040 then 3377746965823497 else if a = 16776976 then 281479271743489 else if a = 16776880 then 7881415313719321 else
  if a = 16776848 then 3377746965823497 else if a = 16776816 then 281479271743489 else if a = 16776784 then 281479271743489 else
  if a = 16777032 then 2251829878849541 else if a = 16776968 then 281479271743489 else if a = 16776872 then 6755498226745365 else
  if a = 16776840 then 2251829878849541 else if a = 16776808 then 281479271743489 else if a = 16776776 then 281479271743489 else
  if a = 16777024 then 1125912791875585 else if a = 16776960 then 281479271743489 else if a = 16776864 then 5629581139771409 else
  if a = 16776832 then 1125912791875585 else if a = 16776800 then 281479271743489 else if a = 16776768 then 281479271743489 else
  if a = 16776896 then 1 else if a = 16776704 then 1 else if a = 16776688 then 33554432 else
  if a = 16776680 then 118119665664 else if a = 16776672 then 119008 else if a = 16776664 then 8388608 else
  if a = 16776656 then 12 else if a = 16776648 then 94 else if a = 16776640 then 448 else
  if a = 16776632 then 230 else if a = 16776624 then 4800 else if a = 16776616 then 30 else
  if a = 16776608 then 360 else if a = 16776600 then 31 else if a = 16776592 then 24 else
  if a = 16776584 then 9 else if a = 16776576 then 3 else if a = 16776568 then 8388608 else
  if a = 16776560 then 12 else if a = 16776552 then 71 else if a = 16776544 then 384 else
  if a = 16776536 then 207 else if a = 16776528 then 4272 else if a = 16776520 then 20 else
  if a = 16776512 then 414 else if a = 16776504 then 37 else if a = 16776496 then 23 else
  if a = 16776488 then 10 else if a = 16776480 then 2 else if a = 16776472 then 8388608 else
  if a = 16776464 then 12 else if a = 16776456 then 48 else if a = 16776448 then 384 else
  if a = 16776440 then 184 else if a = 16776432 then 3744 else if a = 16776424 then 10 else
  if a = 16776416 then 414 else if a = 16776408 then 37 else if a = 16776400 then 23 else
  if a = 16776392 then 10 else if a = 16776384 then 1 else if a = 16776376 then 8388608 else
  if a = 16776368 then 12 else if a = 16776360 then 25 else if a = 16776352 then 384 else
  if a = 16776344 then 161 else if a = 16776336 then 3216 else if a = 16776328 then 0 else
  if a = 16776320 then 414 else if a = 16776312 then 37 else if a = 16776304 then 23 else
  if a = 16776296 then 10 else if a = 16776288 then 0 else
  s.getMem a

/-- The setup routine writes only inside `[DATA.base, DATA.base + 800)`. -/
theorem tabMem_out (s : MachineState) (a : Word)
    (ha : a.toNat < Rv.DATA.base ∨ Rv.DATA.base + 800 ≤ a.toNat) : tabMem s a = s.getMem a := by
  have ne (c : Word) (hc : Rv.DATA.base ≤ c.toNat ∧ c.toNat < Rv.DATA.base + 800) : a ≠ c := by
    rintro rfl; omega
  simp (disch := apply ne; decide) only [tabMem, if_neg]

/-- `tabMem` only reads the underlying memory at the address itself. -/
theorem tabMem_congr (s t : MachineState) (a : Word) (h : s.getMem a = t.getMem a) : tabMem s a = tabMem t a := by
  unfold tabMem; rw [h]

theorem tabMem_low (s : MachineState) (a : Word) (ha : a.toNat < Rv.DATA.base) : tabMem s a = s.getMem a :=
  tabMem_out s a (.inl ha)

set_option maxRecDepth 10000 in
/-- After the setup routine the whole table is in memory, given the embedded tail and a zero padding word. -/
theorem tabMem_loaded (s : MachineState)
    (tail : ∀ j, 100 ≤ j → j < 116 → s.getMem (BitVec.ofNat 64 (Rv.DATA.base + 8 * j)) = Image.dataDw j)
    (zero : ∀ a : Word, Rv.DATA.base ≤ a.toNat → a.toNat < Rv.DATA.base + 800 → s.getMem a = 0) :
    ∀ j < 116, tabMem s (BitVec.ofNat 64 (Rv.DATA.base + 8 * j)) = Image.dataDw j := by
  intro j hj
  have hz (k : ℕ) (hk : k < 100) (hs : tabMem s (BitVec.ofNat 64 (Rv.DATA.base + 8 * k)) =
      s.getMem (BitVec.ofNat 64 (Rv.DATA.base + 8 * k))) (hd : Image.dataDw k = 0) :
      tabMem s (BitVec.ofNat 64 (Rv.DATA.base + 8 * k)) = Image.dataDw k := by
    rw [hs, hd, zero _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Rv.DATA]; omega)]; omega)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Rv.DATA]; omega)]; simp only [Rv.DATA]; omega)]
  rcases Nat.lt_or_ge j 100 with h' | h'
  · interval_cases j <;> first | exact hz _ (by decide) rfl (by unfold Image.dataDw; rfl) | rfl
  · rw [tabMem_out _ _ (.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Rv.DATA]; omega)]; omega))]
    exact tail j h' hj

theorem tabMem_loaded' {s t : MachineState}
    (tail : ∀ j, 100 ≤ j → j < 116 → s.getMem (BitVec.ofNat 64 (Rv.DATA.base + 8 * j)) = Image.dataDw j)
    (zero : ∀ a : Word, Rv.DATA.base ≤ a.toNat → a.toNat < Rv.DATA.base + 800 → s.getMem a = 0)
    (mem : ∀ a, Rv.DATA.base ≤ a.toNat → t.getMem a = tabMem s a) : Image.Loaded t := by
  intro j hj
  rw [mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Rv.DATA]; omega)]; omega)]
  exact tabMem_loaded s tail zero j hj

end ShrincsGolfCandidate.BigRung.M.Lib

#print axioms ShrincsGolfCandidate.BigRung.M.Lib.tabMem_loaded
