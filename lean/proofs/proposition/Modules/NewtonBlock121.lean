import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit121Part00 {q : ℕ} (hlo : 1255781892287261751206323216 ≤ q) (hhi : q < 1255781892287261751206323220) :
    alekseyevHit q 95 := by
  have h : checkWindow 95 1255781892287261751206323216 1255781892287261751206323220 [
    ⟨1255781892287261751206323216, 1255781892287261751206323218, 95⟩,
    ⟨1255781892287261751206323219, 1255781892287261751206323219, 95⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block121 : Segment := ⟨1255781892287261751206323216, 1255781892287261751206323219, 95⟩

theorem valid121 : validSegment block121 := by
  intro q hlo hhi
  change 1255781892287261751206323216 ≤ q at hlo
  change q ≤ 1255781892287261751206323219 at hhi
  change alekseyevHit q 95
  exact hit121Part00 (by omega) (by omega)

end NewtonInterval
