import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit001Part00 {q : ℕ} (hlo : 2 ≤ q) (hhi : q < 3) :
    alekseyevHit q 1 := by
  have h : checkWindow 1 2 3 [
    ⟨2, 2, 1⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block001 : Segment := ⟨2, 2, 1⟩

theorem valid001 : validSegment block001 := by
  intro q hlo hhi
  change 2 ≤ q at hlo
  change q ≤ 2 at hhi
  change alekseyevHit q 1
  exact hit001Part00 (by omega) (by omega)

end NewtonInterval
