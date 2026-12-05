import ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayerCopy

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire TopCache
open Machine.Rv Machine.Base Machine.BuildTree Machine.Images CarryCachedLayerData
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option Elab.async false

structure CopiesPost (s : MachineState) (leaf level rem ab : Nat) (cache : Table) (t : MachineState) : Prop where
  pc : t.pc = nextCopyPC (level+rem)
  count : t.getReg .x23 = BitVec.ofNat 64 (level+rem)
  regs : RegsPreserved copyClob s t
  high : HighMemEqOutside [] s t
  narr : NarrEqExcept (fun j => ∃ h, level ≤ h ∧ h < level+rem ∧ j = ab+h) s t
  nodes : ∀ h, level ≤ h → h < level+rem → NarrAt t (ab+h) (cache (h,sibling (leaf/2^h)))
  cached : CarryCache.CacheAt t cache

theorem copy_loop {image : Image} (lay : Layout image) (leaf ab : Nat)
    (hf : leaf < 512) (hab : ab+9 ≤ N_NARR) (cache : Table) :
    ∀ rem level (s : MachineState), level+rem ≤ 9 → s.pc = nextCopyPC level →
      s.getReg .x20 = BitVec.ofNat 64 leaf → s.getReg .x23 = BitVec.ofNat 64 level →
      s.getReg .x8 = BitVec.ofNat 64 ab → CarryCache.CacheAt s cache →
      ∃ t, Steps image s (23*rem) (23*rem) t ∧ CopiesPost s leaf level rem ab cache t := by
  intro rem
  induction rem with
  | zero =>
    intro level s hb hp h20 h23 h8 hc
    exact ⟨s,Steps.refl s,by simpa using hp,by simpa using h23,RegsPreserved.refl _ _,
      HighMemEqOutside.refl _ _,NarrEqExcept.refl _ _,fun h h1 h2 => by omega,hc⟩
  | succ rem ih =>
    intro level s hb hp h20 h23 h8 hc
    have hl : level < 9 := by omega
    obtain ⟨u,hs,hspec⟩ := copy_step lay leaf level ab hf hl hab cache s
      (by simpa [nextCopyPC,hl] using hp) h20 h23 h8 hc
    obtain ⟨t,ht,htspec⟩ := ih (level+1) u (by omega) hspec.pc
      (by rw [hspec.regs .x20 (by decide),h20]) hspec.count
      (by rw [hspec.regs .x8 (by decide),h8]) hspec.cached
    have hend : level+1+rem = level+(rem+1) := by omega
    refine ⟨t,Steps.of_eq (hs.trans ht) (by omega) (by omega),?_,?_,
      hspec.regs.trans htspec.regs (fun _ h => h) (fun _ h => h),
      hspec.high.trans htspec.high,?_,?_,htspec.cached⟩
    · simpa only [hend] using htspec.pc
    · simpa only [hend] using htspec.count
    · exact (hspec.narr.mono (fun j hj => ⟨level,le_rfl,by omega,hj⟩)).trans
        (htspec.narr.mono (fun j ⟨h,h1,h2,hj⟩ => ⟨h,by omega,by omega,hj⟩))
    · intro h h1 h2
      by_cases he : h = level
      · subst h
        apply htspec.narr.narrAt (by omega) _ hspec.node
        rintro ⟨h,h1,h2,hj⟩; omega
      · exact htspec.nodes h (by omega) (by omega)

/-- All nine siblings are copied without changing the cache or other signature slots. -/
theorem copy_auth {image : Image} (lay : Layout image) (leaf ab : Nat)
    (hf : leaf < 512) (hab : ab+9 ≤ N_NARR) (cache : Table)
    (s : MachineState) (hpc : s.pc = PC 152)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 ab) (hc : CarryCache.CacheAt s cache) :
    ∃ t, Steps image s 212 212 t ∧ t.pc = PC 209 ∧
      t.getReg .x14 = 0#64 ∧ t.getReg .x15 = 0#64 ∧ t.getReg .x16 = 0#64 ∧
      RegsPreserved copyClob s t ∧ HighMemEqOutside [] s t ∧
      NarrEqExcept (fun j => ∃ h < 9, j = ab+h) s t ∧
      (∀ h < 9, NarrAt t (ab+h) ((TopCache.auth cache leaf).getD h 0)) ∧
      CarryCache.CacheAt t cache := by
  obtain ⟨u,hi,hpcu,h23u,hru,hmu⟩ := copy_init lay s hpc
  obtain ⟨v,hl,hspec⟩ := copy_loop lay leaf ab hf hab cache 9 0 u (by decide) hpcu
    ((hru .x20 (by decide)).trans h20) h23u ((hru .x8 (by decide)).trans h8)
    (hc.of_mem (fun _ _ _ _ _ => hmu _))
  obtain ⟨t,hz,hpct,h14,h15,h16,hrt,hmt⟩ := copy_zero lay v (by simpa [nextCopyPC] using hspec.pc)
  have hhigh := ((HighMemEqOutside.of_eq hmu).trans hspec.high).trans (HighMemEqOutside.of_eq hmt)
  refine ⟨t,Steps.of_eq ((hi.trans hl).trans hz) rfl rfl,hpct,h14,h15,h16,
    (hru.trans (c := copyClob) hspec.regs (by decide) (fun _ h => h)).trans hrt (fun _ h => h) (by decide),
    hhigh,?_,?_,cache_of_high hc hhigh⟩
  · exact ((NarrEqExcept.of_eq hmu).trans (hspec.narr.mono (fun j ⟨h,_,hh,hj⟩ => ⟨h,hh,hj⟩))).trans (NarrEqExcept.of_eq hmt)
  · intro h hh
    have hn := hspec.nodes h (by omega) hh
    have he : (TopCache.auth cache leaf).getD h 0 = cache (h,sibling (leaf/2^h)) := by
      simp [TopCache.auth,TopCache.authAt,List.getD,hh]
    rw [he]
    exact ⟨(hmt _).trans hn.1,(hmt _).trans hn.2.1,(hmt _).trans hn.2.2⟩

end ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayer
