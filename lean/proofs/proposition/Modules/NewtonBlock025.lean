import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit025Part00 {q : ℕ} (hlo : 165059 ≤ q) (hhi : q < 177612) :
    alekseyevHit q 21 := by
  have h : checkWindow 21 165059 177612 [
    ⟨165059, 165059, 21⟩,
    ⟨165060, 165061, 21⟩,
    ⟨165062, 165067, 21⟩,
    ⟨165068, 165079, 21⟩,
    ⟨165080, 165108, 21⟩,
    ⟨165109, 165177, 21⟩,
    ⟨165178, 165312, 21⟩,
    ⟨165313, 165608, 21⟩,
    ⟨165609, 166260, 21⟩,
    ⟨166261, 167656, 21⟩,
    ⟨167657, 170739, 21⟩,
    ⟨170740, 177611, 21⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit025Part01 {q : ℕ} (hlo : 177612 ≤ q) (hhi : q < 314151) :
    alekseyevHit q 21 := by
  have h : checkWindow 21 177612 314151 [
    ⟨177612, 193489, 21⟩,
    ⟨193490, 232979, 21⟩,
    ⟨232980, 273636, 21⟩,
    ⟨273637, 294736, 21⟩,
    ⟨294737, 305031, 21⟩,
    ⟨305032, 309933, 21⟩,
    ⟨309934, 312221, 21⟩,
    ⟨312222, 313286, 21⟩,
    ⟨313287, 313770, 21⟩,
    ⟨313771, 314007, 21⟩,
    ⟨314008, 314107, 21⟩,
    ⟨314108, 314150, 21⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit025Part02 {q : ℕ} (hlo : 314151 ≤ q) (hhi : q < 314181) :
    alekseyevHit q 21 := by
  have h : checkWindow 21 314151 314181 [
    ⟨314151, 314167, 21⟩,
    ⟨314168, 314175, 21⟩,
    ⟨314176, 314178, 21⟩,
    ⟨314179, 314179, 21⟩,
    ⟨314180, 314180, 21⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block025 : Segment := ⟨165059, 314180, 21⟩

theorem valid025 : validSegment block025 := by
  intro q hlo hhi
  change 165059 ≤ q at hlo
  change q ≤ 314180 at hhi
  change alekseyevHit q 21
  by_cases h00 : q < 177612
  · exact hit025Part00 (by omega) h00
  by_cases h01 : q < 314151
  · exact hit025Part01 (by omega) h01
  exact hit025Part02 (by omega) (by omega)

end NewtonInterval
