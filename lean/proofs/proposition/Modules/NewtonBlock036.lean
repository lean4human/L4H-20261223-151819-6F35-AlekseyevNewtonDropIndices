import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit036Part00 {q : ℕ} (hlo : 57833191 ≤ q) (hhi : q < 57847704) :
    alekseyevHit q 30 := by
  have h : checkWindow 30 57833191 57847704 [
    ⟨57833191, 57833191, 30⟩,
    ⟨57833192, 57833195, 30⟩,
    ⟨57833196, 57833205, 30⟩,
    ⟨57833206, 57833229, 30⟩,
    ⟨57833230, 57833278, 30⟩,
    ⟨57833279, 57833389, 30⟩,
    ⟨57833390, 57833641, 30⟩,
    ⟨57833642, 57834200, 30⟩,
    ⟨57834201, 57835012, 30⟩,
    ⟨57835013, 57836627, 30⟩,
    ⟨57836628, 57840245, 30⟩,
    ⟨57840246, 57847703, 30⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit036Part01 {q : ℕ} (hlo : 57847704 ≤ q) (hhi : q < 106456656) :
    alekseyevHit q 30 := by
  have h : checkWindow 30 57847704 106456656 [
    ⟨57847704, 57863771, 30⟩,
    ⟨57863772, 57897859, 30⟩,
    ⟨57897860, 57969792, 30⟩,
    ⟨57969793, 58122230, 30⟩,
    ⟨58122231, 58445750, 30⟩,
    ⟨58445751, 59135280, 30⟩,
    ⟨59135281, 60620008, 30⟩,
    ⟨60620009, 63881133, 30⟩,
    ⟨63881134, 71360172, 30⟩,
    ⟨71360173, 90156139, 30⟩,
    ⟨90156140, 100918526, 30⟩,
    ⟨100918527, 106456655, 30⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit036Part02 {q : ℕ} (hlo : 106456656 ≤ q) (hhi : q < 111704955) :
    alekseyevHit q 30 := by
  have h : checkWindow 30 106456656 111704955 [
    ⟨106456656, 109186406, 30⟩,
    ⟨109186407, 110504531, 30⟩,
    ⟨110504532, 111134853, 30⟩,
    ⟨111134854, 111434733, 30⟩,
    ⟨111434734, 111577117, 30⟩,
    ⟨111577118, 111644849, 30⟩,
    ⟨111644850, 111676762, 30⟩,
    ⟨111676763, 111692225, 30⟩,
    ⟨111692226, 111699544, 30⟩,
    ⟨111699545, 111702824, 30⟩,
    ⟨111702825, 111704295, 30⟩,
    ⟨111704296, 111704954, 30⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit036Part03 {q : ℕ} (hlo : 111704955 ≤ q) (hhi : q < 111705481) :
    alekseyevHit q 30 := by
  have h : checkWindow 30 111704955 111705481 [
    ⟨111704955, 111705246, 30⟩,
    ⟨111705247, 111705375, 30⟩,
    ⟨111705376, 111705438, 30⟩,
    ⟨111705439, 111705463, 30⟩,
    ⟨111705464, 111705473, 30⟩,
    ⟨111705474, 111705477, 30⟩,
    ⟨111705478, 111705479, 30⟩,
    ⟨111705480, 111705480, 30⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block036 : Segment := ⟨57833191, 111705480, 30⟩

theorem valid036 : validSegment block036 := by
  intro q hlo hhi
  change 57833191 ≤ q at hlo
  change q ≤ 111705480 at hhi
  change alekseyevHit q 30
  by_cases h00 : q < 57847704
  · exact hit036Part00 (by omega) h00
  by_cases h01 : q < 106456656
  · exact hit036Part01 (by omega) h01
  by_cases h02 : q < 111704955
  · exact hit036Part02 (by omega) h02
  exact hit036Part03 (by omega) (by omega)

end NewtonInterval
