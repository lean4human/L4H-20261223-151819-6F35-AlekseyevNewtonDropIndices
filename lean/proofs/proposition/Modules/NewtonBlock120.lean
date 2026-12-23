import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit120Part00 {q : ℕ} (hlo : 1255781892287261751206323215 ≤ q) (hhi : q < 1255781892287261751206323216) :
    alekseyevHit q 96 := by
  have h : checkWindow 96 1255781892287261751206323215 1255781892287261751206323216 [
    ⟨1255781892287261751206323215, 1255781892287261751206323215, 96⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block120 : Segment := ⟨1255781892287261751206323215, 1255781892287261751206323215, 96⟩

theorem valid120 : validSegment block120 := by
  intro q hlo hhi
  change 1255781892287261751206323215 ≤ q at hlo
  change q ≤ 1255781892287261751206323215 at hhi
  change alekseyevHit q 96
  exact hit120Part00 (by omega) (by omega)

end NewtonInterval
