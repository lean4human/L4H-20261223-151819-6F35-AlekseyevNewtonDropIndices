import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit038Part00 {q : ℕ} (hlo : 216002074 ≤ q) (hhi : q < 216028209) :
    alekseyevHit q 32 := by
  have h : checkWindow 32 216002074 216028209 [
    ⟨216002074, 216002075, 32⟩,
    ⟨216002076, 216002081, 32⟩,
    ⟨216002082, 216002094, 32⟩,
    ⟨216002095, 216002128, 32⟩,
    ⟨216002129, 216002195, 32⟩,
    ⟨216002196, 216002345, 32⟩,
    ⟨216002346, 216002682, 32⟩,
    ⟨216002683, 216003435, 32⟩,
    ⟨216003436, 216005104, 32⟩,
    ⟨216005105, 216008112, 32⟩,
    ⟨216008113, 216014345, 32⟩,
    ⟨216014346, 216028208, 32⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit038Part01 {q : ℕ} (hlo : 216028209 ≤ q) (hhi : q < 374662294) :
    alekseyevHit q 32 := by
  have h : checkWindow 32 216028209 374662294 [
    ⟨216028209, 216056712, 32⟩,
    ⟨216056713, 216116618, 32⟩,
    ⟨216116619, 216242909, 32⟩,
    ⟨216242910, 216508869, 32⟩,
    ⟨216508870, 217069959, 32⟩,
    ⟨217069960, 218257320, 32⟩,
    ⟨218257321, 220778189, 32⟩,
    ⟨220778190, 226182781, 32⟩,
    ⟨226182782, 237998021, 32⟩,
    ⟨237998022, 264926247, 32⟩,
    ⟨264926248, 331953388, 32⟩,
    ⟨331953389, 374662293, 32⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit038Part02 {q : ℕ} (hlo : 374662294 ≤ q) (hhi : q < 418109925) :
    alekseyevHit q 32 := by
  have h : checkWindow 32 374662294 418109925 [
    ⟨374662294, 396854345, 32⟩,
    ⟨396854346, 407864635, 32⟩,
    ⟨407864636, 413207889, 32⟩,
    ⟨413207890, 415774244, 32⟩,
    ⟨415774245, 417000423, 32⟩,
    ⟨417000424, 417585293, 32⟩,
    ⟨417585294, 417863609, 32⟩,
    ⟨417863610, 417995615, 32⟩,
    ⟨417995616, 418058721, 32⟩,
    ⟨418058722, 418088611, 32⟩,
    ⟨418088612, 418102808, 32⟩,
    ⟨418102809, 418109924, 32⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit038Part03 {q : ℕ} (hlo : 418109925 ≤ q) (hhi : q < 418115774) :
    alekseyevHit q 32 := by
  have h : checkWindow 32 418109925 418115774 [
    ⟨418109925, 418113128, 32⟩,
    ⟨418113129, 418114575, 32⟩,
    ⟨418114576, 418115232, 32⟩,
    ⟨418115233, 418115530, 32⟩,
    ⟨418115531, 418115658, 32⟩,
    ⟨418115659, 418115719, 32⟩,
    ⟨418115720, 418115751, 32⟩,
    ⟨418115752, 418115765, 32⟩,
    ⟨418115766, 418115770, 32⟩,
    ⟨418115771, 418115772, 32⟩,
    ⟨418115773, 418115773, 32⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block038 : Segment := ⟨216002074, 418115773, 32⟩

theorem valid038 : validSegment block038 := by
  intro q hlo hhi
  change 216002074 ≤ q at hlo
  change q ≤ 418115773 at hhi
  change alekseyevHit q 32
  by_cases h00 : q < 216028209
  · exact hit038Part00 (by omega) h00
  by_cases h01 : q < 374662294
  · exact hit038Part01 (by omega) h01
  by_cases h02 : q < 418109925
  · exact hit038Part02 (by omega) h02
  exact hit038Part03 (by omega) (by omega)

end NewtonInterval
