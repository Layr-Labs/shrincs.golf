import ShrincsGolfCandidate.Bgs4.Machine.WidthDigitScan
import ShrincsGolfCandidate.Bgs4.WidthNativeFlags
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthDigitScan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Codebook
open scoped BigOperators
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

def parity (l : Fin D_LAYERS) : Word := if l.val=3 then 1 else 0

private theorem literal_flag : ∀ (l : Fin D_LAYERS) (e : Fin 80),
    flag ((BitVec.ofNat 8 e.val).zeroExtend 64) (parity l) =
      BitVec.ofNat 64 (WidthNativeFlags.digitBit l.val e.val).toNat := by decide

private theorem lane_bits : ∀ n j : Fin 24,
    (lane n.val).getLsbD j.val = decide (n.val=j.val) := by decide

private theorem turn (b : Bool) (v : Word) :
    (0#64-BitVec.ofNat 64 b.toNat) &&& v = if b then v else 0#64 := by
  cases b
  · exact BitVec.zero_and
  · exact BitVec.allOnes_and

private theorem mask_bits (f : Nat → Word) (b : Nat → Bool) (j : Nat) (hj : j<24) (n : Nat) :
    n≤23 → (∀ i<n, f i=BitVec.ofNat 64 (b i).toNat) →
    (mask f n).getLsbD j = if j<n then b j else false := by
  induction n with
  | zero => simp [mask]
  | succ n ih =>
    intro hn law
    rw [mask,law n (by omega),turn,BitVec.getLsbD_or,ih (by omega) (fun i hi => law _ (by omega))]
    have laneEq := lane_bits ⟨n,by omega⟩ ⟨j,hj⟩
    change (lane n).getLsbD j = decide (n=j) at laneEq
    by_cases eq : n=j
    · subst j
      cases b n <;> simp_all
    · by_cases small : j<n
      · cases b n <;> simp_all [show j<n+1 by omega]
      · cases b n <;> simp_all [show ¬j<n+1 by omega]

private theorem tally_nat (f : Nat → Word) (b : Nat → Bool) (n : Nat) :
    (∀ i<n, f i=BitVec.ofNat 64 (b i).toNat) →
    tally f n=BitVec.ofNat 64 (∑ i : Fin n, (b i.val).toNat) := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    intro law
    rw [tally,law n (by omega),ih (fun i _ => law i (by omega)), Fin.sum_univ_castSucc, BitVec.ofNat_add]
    rfl

private theorem cutoff : ∀ l : Fin D_LAYERS,
    ((if (BitVec.ofNat 64 l.val).ult 3#64 then 1#64 else 0#64)+8#64) =
        BitVec.ofNat 64 (WidthBook.minima l.val) := by decide

/-- Execute the actual signer/verifier narrow-digit loop on the donor's validated tape. -/
theorem scan_valid {img : Image} {base : Word} (loaded : CodeAt img base code)
    (l : Fin D_LAYERS) {ans : BitVec 256} {v : WotsDigits} (valid : decodeWots l.val ans=some v)
    (s : MachineState) (pc : s.pc=base) (layer : s.getReg .x3=BitVec.ofNat 64 l.val)
    (len : s.getReg .x29=BitVec.ofNat 64 (htL l.val)) (par : s.getReg .x30=parity l)
    (data : ∀ i : Fin (htL l.val),s.getByte (ptr i.val)=BitVec.ofNat 8 (wotsNat v i.val)) :
    ∃ t, Steps img s (10+13*htL l.val) (10+13*htL l.val) t ∧
      t.pc=(if WidthBook.minima l.val ≤ WidthBook.narrowCount l.val v then base+92 else base+136) ∧
      (∀ i : Fin (htL l.val), (t.getReg .x12).getLsbD i.val=WidthNativeFlags.digitBit l.val (wotsNat v i.val)) ∧
      t.getReg .x13=BitVec.ofNat 64 (WidthBook.narrowCount l.val v) ∧
      RegsPreserved clob s t ∧ ∀ a,t.getMem a=s.getMem a := by
  let f := fun j => flag ((s.getByte (ptr j)).zeroExtend 64) (parity l)
  let b := fun j => WidthNativeFlags.digitBit l.val (wotsNat v j)
  have hl : l.val<4 := l.isLt
  have hn := htL_le_23 l.val
  have pos : 0<htL l.val := (by decide : ∀ i : Fin D_LAYERS,0<htL i.val) l
  have law : ∀ j<htL l.val,f j=BitVec.ofNat 64 (b j).toNat := by
    intro j hj
    have jlt : j<23 := by omega
    have dlt : wotsNat v j<80 := by simpa [wotsNat,jlt] using (v ⟨j,jlt⟩).isLt
    dsimp only [f,b]
    rw [data ⟨j,hj⟩]
    exact literal_flag l ⟨_,dlt⟩
  have count := WidthNativeFlags.sum_eq hl valid
  change (∑ i : Fin (htL l.val), (b i.val).toNat) = WidthBook.narrowCount l.val v at count
  have totals := (tally_nat f b (htL l.val) law).trans (congrArg (BitVec.ofNat 64) count)
  have nc : WidthBook.narrowCount l.val v ≤ 23 := by
    rw [←count]
    calc
      _ ≤ ∑ _i : Fin (htL l.val), 1 := Finset.sum_le_sum (fun i _ => Bool.toNat_le _)
      _ ≤ _ := by simpa using hn
  have lim : WidthBook.minima l.val<2^64 := by unfold WidthBook.minima;split <;> decide
  obtain ⟨t,st,next,m,c,fr,mem⟩ := scan loaded (htL l.val) pos hn (parity l) s pc len par
  change t.pc=(if (tally f (htL l.val)).ult _ then _ else _) at next
  rw [layer,cutoff,totals,BitVec.ult_eq_decide,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : WidthBook.narrowCount l.val v<2^64),Nat.mod_eq_of_lt lim] at next
  refine ⟨t,st,?_,?_,c.trans totals,fr,mem⟩
  · by_cases ok : WidthBook.minima l.val ≤ WidthBook.narrowCount l.val v
    · simpa only [if_pos ok,decide_eq_false (Nat.not_lt.mpr ok),Bool.false_eq_true,if_false] using next
    · simpa only [if_neg ok,decide_eq_true (Nat.lt_of_not_ge ok),if_true] using next
  · intro i
    rw [m,mask_bits f b i.val (by omega) (htL l.val) hn law,if_pos i.isLt]

#print axioms scan_valid
end ShrincsGolfCandidate.Bgs4.Machine.WidthDigitScan
