import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit031Part00 {q : ℕ} (hlo : 8086122 ≤ q) (hhi : q < 8107055) :
    alekseyevHit q 27 := by
  have h : checkWindow 27 8086122 8107055 [
    ⟨8086122, 8086122, 27⟩,
    ⟨8086123, 8086125, 27⟩,
    ⟨8086126, 8086133, 27⟩,
    ⟨8086134, 8086154, 27⟩,
    ⟨8086155, 8086199, 27⟩,
    ⟨8086200, 8086300, 27⟩,
    ⟨8086301, 8086533, 27⟩,
    ⟨8086534, 8087061, 27⟩,
    ⟨8087062, 8088241, 27⟩,
    ⟨8088242, 8090672, 27⟩,
    ⟨8090673, 8095923, 27⟩,
    ⟨8095924, 8107054, 27⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit031Part01 {q : ℕ} (hlo : 8107055 ≤ q) (hhi : q < 15488489) :
    alekseyevHit q 27 := by
  have h : checkWindow 27 8107055 15488489 [
    ⟨8107055, 8130763, 27⟩,
    ⟨8130764, 8181325, 27⟩,
    ⟨8181326, 8290193, 27⟩,
    ⟨8290194, 8526602, 27⟩,
    ⟨8526603, 9052354, 27⟩,
    ⟨9052355, 10280668, 27⟩,
    ⟨10280669, 12801963, 27⟩,
    ⟨12801964, 14193708, 27⟩,
    ⟨14193709, 14900161, 27⟩,
    ⟨14900162, 15244908, 27⟩,
    ⟨15244909, 15410060, 27⟩,
    ⟨15410061, 15488488, 27⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit031Part02 {q : ℕ} (hlo : 15488489 ≤ q) (hhi : q < 15558741) :
    alekseyevHit q 27 := by
  have h : checkWindow 27 15488489 15558741 [
    ⟨15488489, 15525549, 27⟩,
    ⟨15525550, 15543093, 27⟩,
    ⟨15543094, 15551339, 27⟩,
    ⟨15551340, 15555148, 27⟩,
    ⟨15555149, 15556992, 27⟩,
    ⟨15556993, 15557809, 27⟩,
    ⟨15557810, 15558330, 27⟩,
    ⟨15558331, 15558561, 27⟩,
    ⟨15558562, 15558663, 27⟩,
    ⟨15558664, 15558710, 27⟩,
    ⟨15558711, 15558729, 27⟩,
    ⟨15558730, 15558740, 27⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit031Part03 {q : ℕ} (hlo : 15558741 ≤ q) (hhi : q < 15558747) :
    alekseyevHit q 27 := by
  have h : checkWindow 27 15558741 15558747 [
    ⟨15558741, 15558745, 27⟩,
    ⟨15558746, 15558746, 27⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block031 : Segment := ⟨8086122, 15558746, 27⟩

theorem valid031 : validSegment block031 := by
  intro q hlo hhi
  change 8086122 ≤ q at hlo
  change q ≤ 15558746 at hhi
  change alekseyevHit q 27
  by_cases h00 : q < 8107055
  · exact hit031Part00 (by omega) h00
  by_cases h01 : q < 15488489
  · exact hit031Part01 (by omega) h01
  by_cases h02 : q < 15558741
  · exact hit031Part02 (by omega) h02
  exact hit031Part03 (by omega) (by omega)

end NewtonInterval
