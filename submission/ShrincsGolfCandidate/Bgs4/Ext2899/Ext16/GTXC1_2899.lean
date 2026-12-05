import ShrincsGolfCandidate.Bgs4.Ext2899.ConvOccVec12

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Ext16
open ShrincsGolfCandidate.Bgs4.Ext2899.ConvOcc

def v0X : Vec12 := ⟨0, 1027402497887390402092618709199182888345085, 83669833930407043431023095420564657102642537, 321351787921962874575500577890623592444328787, 679690709361899808234874164669251019226807434, 1122428003804406301914633233019286977888416416, 1624264933583884812123024425837373527008976076, 2165610667413816367213590835029370723893821661, 2730555922752500284177362999685770146952700429, 3306186572970275156012914025857958065898742048, 3882176762012258377145586299253202576761894250, 1461501637330902918203684832716283019655932542976⟩
def vecX (q : Nat) : Nat → Vec12
  | 0 => v0X
  | s + 1 => clampedStepWin (mkWfTable fuD180) (win11Iter128 q).2 (vecX q s)
def XCv (q : Nat) : Nat := if q = 0 then 0 else expShifted (binomRowUb16 q) (vecX q 8) 0

theorem XCv_1 : XCv 1 = 75 := by decide +kernel
theorem XCv_2 : XCv 2 = 33440370 := by decide +kernel
theorem XCv_3 : XCv 3 = 364154611 := by decide +kernel
theorem XCv_4 : XCv 4 = 2165605386 := by decide +kernel
theorem XCv_5 : XCv 5 = 9365163541 := by decide +kernel
theorem XCv_6 : XCv 6 = 32957897203 := by decide +kernel
theorem XCv_7 : XCv 7 = 100102078426 := by decide +kernel
theorem XCv_8 : XCv 8 = 271867752717 := by decide +kernel
theorem XCv_9 : XCv 9 = 675836281348 := by decide +kernel
theorem XCv_10 : XCv 10 = 1563119205026 := by decide +kernel
theorem XCv_11 : XCv 11 = 3404127974722 := by decide +kernel
theorem XCv_12 : XCv 12 = 7044016976659 := by decide +kernel
theorem XCv_13 : XCv 13 = 13947677192551 := by decide +kernel
theorem XCv_14 : XCv 14 = 26576131869227 := by decide +kernel
theorem XCv_15 : XCv 15 = 48951971949941 := by decide +kernel
theorem XCv_16 : XCv 16 = 87492020764717 := by decide +kernel
theorem XCv_17 : XCv 17 = 152211871485824 := by decide +kernel
theorem XCv_18 : XCv 18 = 258440644579522 := by decide +kernel
theorem XCv_19 : XCv 19 = 429226853406944 := by decide +kernel
theorem XCv_20 : XCv 20 = 698669504218474 := by decide +kernel
theorem XCv_21 : XCv 21 = 1116474660197435 := by decide +kernel
theorem XCv_22 : XCv 22 = 1754119183423253 := by decide +kernel
theorem XCv_23 : XCv 23 = 2713103139382375 := by decide +kernel
theorem XCv_24 : XCv 24 = 4135893749002091 := by decide +kernel
theorem XCv_25 : XCv 25 = 6220310635064332 := by decide +kernel
theorem XCv_26 : XCv 26 = 9238278810796856 := by decide +kernel
theorem XCv_27 : XCv 27 = 13560087383943880 := by decide +kernel
theorem XCv_28 : XCv 28 = 19685543962119794 := by decide +kernel
theorem XCv_29 : XCv 29 = 28283713660582200 := by decide +kernel
theorem XCv_30 : XCv 30 = 40243284686184660 := by decide +kernel
theorem XCv_31 : XCv 31 = 56736017889724598 := by decide +kernel
theorem XCv_32 : XCv 32 = 79296224673263805 := by decide +kernel
theorem XCv_33 : XCv 33 = 109919786602459940 := by decide +kernel
theorem XCv_34 : XCv 34 = 151186892701007697 := by decide +kernel
theorem XCv_35 : XCv 35 = 206413439848464540 := by decide +kernel

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext16
