import ShrincsGolfCandidate.BigRung.M.Tree.STreeContract
import ShrincsGolfCandidate.BigRung.M.Tree.Blocks.STREE
import ShrincsGolfCandidate.BigRung.M.Main.SignContracts
import ShrincsGolfCandidate.BigRung.M.Main.Blocks.SignLayers

namespace ShrincsGolfCandidate.BigRung.M.Tree.STREE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv (wordsToNat)
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches read128 tailBit)
open M.Main.SignContracts (StreeSpec layerProg layerSlot0 sigSlot Scratch InSlots InTail)
open OTSKEY (nl nw slot0 bit0 xd)
open REDUCE (WN)

private theorem keyWords (s : MachineState) (sk : SecretKey)
    (hw : ∀ j : Fin 4, s.getMem (WN (32+8*j)) = sk.extractLsb' (64*j) 64) : skOf s = sk := by
  have w0 : s.getMem 32 = sk.extractLsb' 0 64 := hw 0
  have w1 : s.getMem 40 = sk.extractLsb' 64 64 := hw 1
  have w2 : s.getMem 48 = sk.extractLsb' 128 64 := hw 2
  have w3 : s.getMem 56 = sk.extractLsb' 192 64 := hw 3
  unfold skOf; rw [w0,w1,w2,w3]; apply BitVec.eq_of_toNat_eq
  simp only [wordsToNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  have := sk.isLt; omega

private theorem slotBase : ∀ i : Fin LAYERS, slot0 i = 2048+16*layerSlot0 i := by decide

private theorem signBudget (i : Fin LAYERS) (sel : ℕ) (ds : List ℕ) (hy : sel < size i) :
    steps i (some (sel,ds)) ≤ 2^31 ∧ cycles i (some (sel,ds)) ≤ 2^32 := by
  have eq (cost rate : ℕ) : total i (some (sel,ds)) cost rate = total i (some (0,[])) cost rate := by
    have recordSel : machineSel (some (sel,ds)) < size i := hy
    have recordZero : machineSel (some (0,[])) < size i := Nat.two_pow_pos _
    simp only [total, leafCost, if_pos recordSel, if_pos recordZero, Option.isSome_some]
  rw [steps,cycles,eq, eq]
  exact (show ∀ j : Fin LAYERS, steps j (some (0,[])) ≤ 2^31 ∧ cycles j (some (0,[])) ≤ 2^32 by decide) i

theorem signSpec (H : Hash) (sk : SecretKey) : StreeSpec H M.Tree.Blocks.Sign.stree.entry sk := by
  intro s i tau sel digits pc entry regTau tauBound regSel selBound ptr dlen dbd dbyte _sp loaded link skw _slots
    zeroTail cb nb pb
  change tau < 2^(HYPERTREE_BITS-offset i-ht i) at tauBound
  change sel < size i at selBound
  change digits.length = nl i at dlen
  change ∀ c < nl i, digits.getD c 0 < nw i at dbd
  have sizes := (show ∀ j : Fin LAYERS, 2^(HYPERTREE_BITS-offset j-ht j) ≤ 2^40 ∧
      2^(HYPERTREE_BITS-offset j-ht j)*size j ≤ 2^40 ∧ nw j < 256 ∧ bit0 j+nl j ≤ 256 by decide) i
  have htau : (s.getReg .x11).toNat = tau := by rw [regTau,toNat_ofNat_lt (by omega)]
  have digit (j : ℕ) (hj : j < nl i) : xd s j = digits.getD j 0 := by
    change (s.getByte (M.Dig.DECODE.xdAddr j)).toNat = _
    rw [dbyte j hj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := dbd j hj; have := sizes.2.2.1; omega)]
  have digits_eq : digits = (List.range (nl i)).map (xd s) := by
    apply List.ext_getElem
    · simpa only [List.length_map,List.length_range] using dlen
    · intro j hj _; have hj' : j < nl i := by omega
      rw [List.getElem_map,List.getElem_range,digit j hj',List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]; rfl
  let ch : Choice := some (sel,digits)
  have pre : Pre i ch s := by
    refine ⟨by rw [entry]; exact OTSKEY.EntryAt.of_loaded i s loaded,?_,regSel,ptr,cb 0 (by decide),cb 1 (by decide),pb,nb,?_,link⟩
    · rw [htau]; exact (Nat.mul_le_mul_right _ (show tau+1 ≤ 2^(HYPERTREE_BITS-offset i-ht i) from tauBound)).trans sizes.2.1
    · intro n ds eq; change some (sel,digits) = some (n,ds) at eq; cases eq
      exact ⟨selBound,digits_eq,fun c hc => (digit c hc).symm ▸ dbd c hc⟩
  have ps : prog i s ch = layerProg sk i tau sel digits := by
    change otsTree _ (skOf s) _ (s.getReg .x11).toNat sel (some digits) = otsTree _ sk _ tau sel (some digits)
    rw [keyWords s sk skw, htau]
  obtain ⟨u,run,ret,post⟩ := contract M.Tree.Blocks.Sign.stree H i ch (fun _ => trivial) s pc pre
  have rr := post.records (by rfl : ch.isSome = true)
  have path := post.path (by rfl : ch.isSome = true)
  have root := post.root; simp only [ps] at run rr path root
  obtain ⟨kb,cbound⟩ := signBudget i sel digits selBound
  refine ⟨u,steps i ch,cycles i ch,run,kb,cbound,ret,root,?_,?_,?_,?_,post.regs .x2 (by decide),
    post.regs .x8 (by decide),post.regs .x9 (by decide),post.regs .x21 (by decide)⟩
  · intro c hc
    change c < nl i at hc
    have addr : 2048+16*(layerSlot0 i+c) = slot0 i+16*c := by rw [slotBase]; omega
    refine ⟨?_, ?_⟩
    · unfold sigSlot; rw [addr]; exact rr.slots c hc
    · have h := rr.bits (bit0 i+c) (by have := sizes.2.2.2; omega)
      have zero : tailBit s (bit0 i+c) = false := zeroTail c hc
      rw [zero, decide_eq_true (by constructor <;> omega), Nat.add_sub_cancel_left] at h
      exact h
  · intro e he
    have addr : 2048+16*(layerSlot0 i+nl i+e) = pathStart i+16*e := by unfold pathStart; rw [slotBase]; omega
    unfold sigSlot; rw [addr]; exact path e he
  · intro b hb free
    have h := rr.bits b hb
    have off : ¬ (bit0 i ≤ b ∧ b < bit0 i+nl i) := by change b < bit0 i ∨ bit0 i+nl i ≤ b at free; omega
    simpa only [decide_eq_false off, Bool.false_and, Bool.or_false] using h
  · intro a ns nslots nt
    apply post.frame a
    have cap := (bounds i).2.1; have nmax := (bounds i).2.2.2.2.2; have sb := slotBase i
    change ¬ ((128 ≤ a.toNat ∧ a.toNat < 176) ∨ (192 ≤ a.toNat ∧ a.toNat < 232) ∨
      (512 ≤ a.toNat ∧ a.toNat < 704) ∨ (832 ≤ a.toNat ∧ a.toNat < 1232) ∨ (8192 ≤ a.toNat ∧ a.toNat < 24576)) at ns
    change ¬ (2048+16*layerSlot0 i ≤ a.toNat ∧ a.toNat < 2048+16*(layerSlot0 i+(nl i+ht i))) at nslots
    change ¬ (5328 ≤ a.toNat ∧ a.toNat < 5360) at nt
    simp only [Wr,LeafWr,scratch,lvPrefix,sigPart,pathStart]
    change ¬ (((_ ∨ _ ∨ _) ∧ _) ∨ (192 ≤ a.toNat ∧ a.toNat < 232) ∨ _)
    omega

#print axioms signSpec

theorem signEntry : M.Tree.Blocks.Sign.stree.entry = M.Main.Blocks.Sign.layers.tree := rfl

end ShrincsGolfCandidate.BigRung.M.Tree.STREE
