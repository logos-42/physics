import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace ProjectionPhysics.SpaceField3D

abbrev Scalar4 : Type := ℤ → ℤ → ℤ → ℤ → ℝ

structure VecField4 where
  x : Scalar4
  y : Scalar4
  z : Scalar4

def Dt (f : Scalar4) (t i j k : ℤ) : ℝ :=
  f (t + 1) i j k - f t i j k

def Dx (f : Scalar4) (t i j k : ℤ) : ℝ :=
  f t (i + 1) j k - f t i j k

def Dy (f : Scalar4) (t i j k : ℤ) : ℝ :=
  f t i (j + 1) k - f t i j k

def Dz (f : Scalar4) (t i j k : ℤ) : ℝ :=
  f t i j (k + 1) - f t i j k

def Div (C : VecField4) (t i j k : ℤ) : ℝ :=
  Dx C.x t i j k + Dy C.y t i j k + Dz C.z t i j k

def CurlX (C : VecField4) (t i j k : ℤ) : ℝ :=
  Dy C.z t i j k - Dz C.y t i j k

def CurlY (C : VecField4) (t i j k : ℤ) : ℝ :=
  Dz C.x t i j k - Dx C.z t i j k

def CurlZ (C : VecField4) (t i j k : ℤ) : ℝ :=
  Dx C.y t i j k - Dy C.x t i j k

def GradX (f : Scalar4) (t i j k : ℤ) : ℝ := Dx f t i j k

def GradY (f : Scalar4) (t i j k : ℤ) : ℝ := Dy f t i j k

def GradZ (f : Scalar4) (t i j k : ℤ) : ℝ := Dz f t i j k

def Grad (f : Scalar4) : VecField4 :=
  { x := GradX f, y := GradY f, z := GradZ f }

def E_of (C : VecField4) : VecField4 :=
  { x := fun t i j k => -Dt C.x t i j k
    , y := fun t i j k => -Dt C.y t i j k
    , z := fun t i j k => -Dt C.z t i j k }

def B_of (C : VecField4) : VecField4 :=
  { x := CurlX C, y := CurlY C, z := CurlZ C }

theorem div_curl_zero (C : VecField4) (t i j k : ℤ) :
    Div (B_of C) t i j k = 0 := by
  unfold Div B_of CurlX CurlY CurlZ Dx Dy Dz
  ring

def Dt_field (C : VecField4) : VecField4 :=
  { x := fun t i j k => Dt C.x t i j k
    , y := fun t i j k => Dt C.y t i j k
    , z := fun t i j k => Dt C.z t i j k }

theorem curl_grad_zero (f : Scalar4) (t i j k : ℤ) :
    CurlX (Grad f) t i j k = 0 ∧ CurlY (Grad f) t i j k = 0 ∧ CurlZ (Grad f) t i j k = 0 := by
  unfold CurlX CurlY CurlZ Grad GradX GradY GradZ Dx Dy Dz
  constructor
  · ring
  · constructor
    · ring
    · ring

theorem dcurl_commute_x (C : VecField4) (t i j k : ℤ) :
    Dt (CurlX C) t i j k = CurlX (Dt_field C) t i j k := by
  unfold CurlX Dt_field Dt Dy Dz
  dsimp
  ring

theorem dcurl_commute_y (C : VecField4) (t i j k : ℤ) :
    Dt (CurlY C) t i j k = CurlY (Dt_field C) t i j k := by
  unfold CurlY Dt_field Dt Dz Dx
  dsimp
  ring

theorem dcurl_commute_z (C : VecField4) (t i j k : ℤ) :
    Dt (CurlZ C) t i j k = CurlZ (Dt_field C) t i j k := by
  unfold CurlZ Dt_field Dt Dx Dy
  dsimp
  ring

theorem faraday_3d_automatic (C : VecField4) (t i j k : ℤ) :
    Dt (B_of C).x t i j k = -CurlX (E_of C) t i j k := by
  unfold B_of E_of CurlX Dt Dy Dz
  dsimp
  ring

theorem faraday_3d_automatic_y (C : VecField4) (t i j k : ℤ) :
    Dt (B_of C).y t i j k = -CurlY (E_of C) t i j k := by
  unfold B_of E_of CurlY Dt Dz Dx
  dsimp
  ring

theorem faraday_3d_automatic_z (C : VecField4) (t i j k : ℤ) :
    Dt (B_of C).z t i j k = -CurlZ (E_of C) t i j k := by
  unfold B_of E_of CurlZ Dt Dx Dy
  dsimp
  ring

theorem magnetic_field_is_curl (C : VecField4) (t i j k : ℤ) :
    (B_of C).x t i j k = CurlX C t i j k := by
  unfold B_of
  rfl

end ProjectionPhysics.SpaceField3D
