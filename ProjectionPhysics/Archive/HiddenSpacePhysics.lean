import ProjectionPhysics.Archive.Clifford

namespace ProjectionPhysics

structure HiddenTriAxis where
  hidden : Int
  real : Int
  imag : Int

def hiddenTriAxisAdd (x y : HiddenTriAxis) : HiddenTriAxis :=
  ⟨x.hidden + y.hidden, x.real + y.real, x.imag + y.imag⟩

instance hiddenTriAxisAddInstance : Add HiddenTriAxis :=
  ⟨hiddenTriAxisAdd⟩

instance : Zero HiddenTriAxis :=
  ⟨⟨0, 0, 0⟩⟩

instance : Neg HiddenTriAxis :=
  ⟨fun x => ⟨-x.hidden, -x.real, -x.imag⟩⟩

theorem HiddenTriAxis.ext {x y : HiddenTriAxis}
    (hh : x.hidden = y.hidden) (hr : x.real = y.real) (hi : x.imag = y.imag) : x = y := by
  cases x
  cases y
  cases hh
  cases hr
  cases hi
  rfl

def hiddenAxis (h : Int) : HiddenTriAxis := ⟨h, 0, 0⟩
def realAxis (r : Int) : HiddenTriAxis := ⟨0, r, 0⟩
def imagAxis (i : Int) : HiddenTriAxis := ⟨0, 0, i⟩

def hiddenProjection (x : HiddenTriAxis) : Int := x.hidden
def realProjection (x : HiddenTriAxis) : Int := x.real
def imagProjection (x : HiddenTriAxis) : Int := x.imag

def convertHiddenToReal (h : Int) : Int := h
def convertRealToImag (r : Int) : Int := r
def convertImagToHidden (i : Int) : Int := i

def convertHiddenToRealAxis (h : Int) : HiddenTriAxis := realAxis h
def convertRealToImagAxis (r : Int) : HiddenTriAxis := imagAxis r
def convertImagToHiddenAxis (i : Int) : HiddenTriAxis := hiddenAxis i

theorem hidden_real_conversion_roundtrip (h : Int) :
    convertHiddenToReal h = h := by
  rfl

theorem real_imag_conversion_roundtrip (r : Int) :
    convertRealToImag r = r := by
  rfl

theorem imag_hidden_conversion_roundtrip (i : Int) :
    convertImagToHidden i = i := by
  rfl

theorem hidden_to_real_axis_preserves_value (h : Int) :
    realProjection (convertHiddenToRealAxis h) = h := by
  rfl

theorem real_to_imag_axis_preserves_value (r : Int) :
    imagProjection (convertRealToImagAxis r) = r := by
  rfl

theorem imag_to_hidden_axis_preserves_value (i : Int) :
    hiddenProjection (convertImagToHiddenAxis i) = i := by
  rfl

def reconstructHiddenTriAxis (x : HiddenTriAxis) : HiddenTriAxis :=
  hiddenAxis (hiddenProjection x) + realAxis (realProjection x) + imagAxis (imagProjection x)

theorem hidden_tri_axis_reconstructs (x : HiddenTriAxis) :
    reconstructHiddenTriAxis x = x := by
  apply HiddenTriAxis.ext
  · change x.hidden + 0 + 0 = x.hidden
    omega
  · change 0 + x.real + 0 = x.real
    omega
  · change 0 + 0 + x.imag = x.imag
    omega

def triAxisDot (x y : HiddenTriAxis) : Int :=
  x.hidden * y.hidden + x.real * y.real + x.imag * y.imag

theorem hidden_real_orthogonal (h r : Int) :
    triAxisDot (hiddenAxis h) (realAxis r) = 0 := by
  simp [triAxisDot, hiddenAxis, realAxis]

theorem hidden_imag_orthogonal (h i : Int) :
    triAxisDot (hiddenAxis h) (imagAxis i) = 0 := by
  simp [triAxisDot, hiddenAxis, imagAxis]

theorem real_imag_orthogonal (r i : Int) :
    triAxisDot (realAxis r) (imagAxis i) = 0 := by
  simp [triAxisDot, realAxis, imagAxis]

structure SpaceMotion where
  x : Int
  y : Int
  z : Int

theorem SpaceMotion.ext {u v : SpaceMotion}
    (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u
  cases v
  cases hx
  cases hy
  cases hz
  rfl

def spaceMotionOf (x : HiddenTriAxis) : SpaceMotion :=
  ⟨x.real, x.imag, x.hidden⟩

def spaceFlow (x y : HiddenTriAxis) : SpaceMotion :=
  ⟨y.real - x.real, y.imag - x.imag, y.hidden - x.hidden⟩

theorem stationary_space_flow (x : HiddenTriAxis) :
    spaceFlow x x = ⟨0, 0, 0⟩ := by
  cases x
  simp [spaceFlow]

theorem space_flow_is_axis_difference (x y : HiddenTriAxis) :
    (spaceFlow x y).x = y.real - x.real ∧
    (spaceFlow x y).y = y.imag - x.imag ∧
    (spaceFlow x y).z = y.hidden - x.hidden := by
  exact ⟨rfl, rfl, rfl⟩

structure SpinorResistance where
  left : Int
  right : Int

def spinorResistanceOf (v : SpaceMotion) : SpinorResistance :=
  ⟨v.z, v.x - v.y⟩

def spinorResistanceIndex (s : SpinorResistance) : Nat :=
  Int.natAbs s.left + Int.natAbs s.right

def massIndexOfMotion (v : SpaceMotion) : Nat :=
  spinorResistanceIndex (spinorResistanceOf v)

theorem mass_is_spinor_resistance (v : SpaceMotion) :
    massIndexOfMotion v = Int.natAbs v.z + Int.natAbs (v.x - v.y) := by
  rfl

theorem stationary_flow_has_zero_spinor_mass (x : HiddenTriAxis) :
    massIndexOfMotion (spaceFlow x x) = 0 := by
  cases x
  simp [massIndexOfMotion, spinorResistanceIndex, spinorResistanceOf, spaceFlow]

theorem hidden_flow_generates_spinor_resistance
    (x y : HiddenTriAxis) (h : y.hidden ≠ x.hidden) :
    (spinorResistanceOf (spaceFlow x y)).left ≠ 0 := by
  intro hz
  apply h
  dsimp [spinorResistanceOf, spaceFlow] at hz
  omega

structure Quark where
  state : HiddenTriAxis
  motion : SpaceMotion

structure QuarkTriplet where
  q1 : Quark
  q2 : Quark
  q3 : Quark

def axisDistance (x y : HiddenTriAxis) : Nat :=
  Int.natAbs (x.hidden - y.hidden) +
  Int.natAbs (x.real - y.real) +
  Int.natAbs (x.imag - y.imag)

def nucleusAxisSpread (t : QuarkTriplet) : Nat :=
  axisDistance t.q1.state t.q2.state +
  axisDistance t.q2.state t.q3.state +
  axisDistance t.q1.state t.q3.state

def freedomIndex (cutoff distance : Nat) : Nat :=
  cutoff - min cutoff distance

def quarkAsymptoticFreedom (t : QuarkTriplet) : Nat :=
  freedomIndex 3 (nucleusAxisSpread t)

def quarkMassIndex (q : Quark) : Nat :=
  massIndexOfMotion q.motion

def nucleusMassIndex (t : QuarkTriplet) : Nat :=
  quarkMassIndex t.q1 + quarkMassIndex t.q2 + quarkMassIndex t.q3 + nucleusAxisSpread t

theorem axisDistance_self (x : HiddenTriAxis) : axisDistance x x = 0 := by
  cases x
  simp [axisDistance]

theorem coincident_quarks_have_maximal_asymptotic_freedom
    (t : QuarkTriplet)
    (h12 : t.q1.state = t.q2.state)
    (h23 : t.q2.state = t.q3.state) :
    nucleusAxisSpread t = 0 ∧ quarkAsymptoticFreedom t = 3 := by
  have hspread : nucleusAxisSpread t = 0 := by
    simp [nucleusAxisSpread, axisDistance, h12, h23]
  constructor
  · exact hspread
  · simp [quarkAsymptoticFreedom, hspread, freedomIndex]

theorem coincident_quark_nucleus_mass_is_internal_resistance
    (t : QuarkTriplet)
    (h12 : t.q1.state = t.q2.state)
    (h23 : t.q2.state = t.q3.state) :
    nucleusMassIndex t = quarkMassIndex t.q1 + quarkMassIndex t.q2 + quarkMassIndex t.q3 := by
  have hspread : nucleusAxisSpread t = 0 :=
    (coincident_quarks_have_maximal_asymptotic_freedom t h12 h23).1
  simp [nucleusMassIndex, hspread]

def emergentTime (path : List HiddenTriAxis) : Nat :=
  path.length

theorem emergent_time_empty : emergentTime [] = 0 := by
  rfl

theorem emergent_time_append (p q : List HiddenTriAxis) :
    emergentTime (p ++ q) = emergentTime p + emergentTime q := by
  simp [emergentTime]

theorem two_nodes_have_two_time_units (x y : HiddenTriAxis) :
    emergentTime [x, y] = 2 := by
  rfl

end ProjectionPhysics
