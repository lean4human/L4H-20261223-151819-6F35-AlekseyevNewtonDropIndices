import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit010Part00 {q : ℕ} (hlo : 177 ≤ q) (hhi : q < 321) :
    alekseyevHit q 10 := by
  have h : checkWindow 10 177 321 [
    ⟨177, 179, 10⟩,
    ⟨180, 184, 10⟩,
    ⟨185, 199, 10⟩,
    ⟨200, 240, 10⟩,
    ⟨241, 283, 10⟩,
    ⟨284, 303, 10⟩,
    ⟨304, 312, 10⟩,
    ⟨313, 317, 10⟩,
    ⟨318, 319, 10⟩,
    ⟨320, 320, 10⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block010 : Segment := ⟨177, 320, 10⟩

theorem valid010 : validSegment block010 := by
  intro q hlo hhi
  change 177 ≤ q at hlo
  change q ≤ 320 at hhi
  change alekseyevHit q 10
  exact hit010Part00 (by omega) (by omega)

end NewtonInterval
