import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit017Part00 {q : ℕ} (hlo : 3684 ≤ q) (hhi : q < 6775) :
    alekseyevHit q 15 := by
  have h : checkWindow 15 3684 6775 [
    ⟨3684, 3686, 15⟩,
    ⟨3687, 3693, 15⟩,
    ⟨3694, 3699, 15⟩,
    ⟨3700, 3714, 15⟩,
    ⟨3715, 3754, 15⟩,
    ⟨3755, 3845, 15⟩,
    ⟨3846, 4051, 15⟩,
    ⟨4052, 4563, 15⟩,
    ⟨4564, 5730, 15⟩,
    ⟨5731, 6346, 15⟩,
    ⟨6347, 6637, 15⟩,
    ⟨6638, 6774, 15⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit017Part01 {q : ℕ} (hlo : 6775 ≤ q) (hhi : q < 6886) :
    alekseyevHit q 15 := by
  have h : checkWindow 15 6775 6886 [
    ⟨6775, 6835, 15⟩,
    ⟨6836, 6859, 15⟩,
    ⟨6860, 6875, 15⟩,
    ⟨6876, 6881, 15⟩,
    ⟨6882, 6884, 15⟩,
    ⟨6885, 6885, 15⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block017 : Segment := ⟨3684, 6885, 15⟩

theorem valid017 : validSegment block017 := by
  intro q hlo hhi
  change 3684 ≤ q at hlo
  change q ≤ 6885 at hhi
  change alekseyevHit q 15
  by_cases h00 : q < 6775
  · exact hit017Part00 (by omega) h00
  exact hit017Part01 (by omega) (by omega)

end NewtonInterval
