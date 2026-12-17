import Target
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable def outerRadius30 (θ : ℝ) : ℝ :=
  -3 * Real.cos θ + Real.sqrt (16 + 9 * Real.cos θ ^ 2)

noncomputable def innerRoot30 (θ : ℝ) : ℝ :=
  -3 * Real.cos θ - Real.sqrt (16 + 9 * Real.cos θ ^ 2)

noncomputable def radius30 (θ φ : ℝ) : ℝ :=
  1 + (outerRadius30 θ - 1) * (1 - Real.cos φ) / 2

noncomputable def torusCoordinates30 (θ φ : ℝ) : P30 :=
  let r := radius30 θ φ
  (3 + r * Real.cos θ, r * Real.sin θ,
    ((outerRadius30 θ - 1) / 2) * Real.sin φ *
      Real.sqrt ((r - innerRoot30 θ) * (r + 1)))

theorem outerRadiusLower30 (θ : ℝ) : 1 < outerRadius30 θ := by
  have hs := Real.sq_sqrt (show 0 ≤ 16 + 9 * Real.cos θ ^ 2 by positivity)
  have hn := Real.sqrt_nonneg (16 + 9 * Real.cos θ ^ 2)
  have hc := Real.cos_le_one θ
  unfold outerRadius30
  by_contra! h
  have hq : 0 ≤ (1 + 3 * Real.cos θ - Real.sqrt (16 + 9 * Real.cos θ ^ 2)) *
      (1 + 3 * Real.cos θ + Real.sqrt (16 + 9 * Real.cos θ ^ 2)) := by
    apply mul_nonneg <;> linarith
  nlinarith

theorem innerRootUpper30 (θ : ℝ) : innerRoot30 θ < -1 := by
  have hs := Real.sq_sqrt (show 0 ≤ 16 + 9 * Real.cos θ ^ 2 by positivity)
  have hn := Real.sqrt_nonneg (16 + 9 * Real.cos θ ^ 2)
  have hc := Real.neg_one_le_cos θ
  unfold innerRoot30
  by_contra! h
  have hq : 0 ≤ (1 - 3 * Real.cos θ - Real.sqrt (16 + 9 * Real.cos θ ^ 2)) *
      (1 - 3 * Real.cos θ + Real.sqrt (16 + 9 * Real.cos θ ^ 2)) := by
    apply mul_nonneg <;> linarith
  nlinarith

theorem radiusLower30 (θ φ : ℝ) : 1 ≤ radius30 θ φ := by
  unfold radius30
  have h := mul_nonneg (sub_nonneg.mpr (outerRadiusLower30 θ).le)
    (sub_nonneg.mpr (Real.cos_le_one φ))
  linarith

theorem torusCoordinates_onSurface30 (θ φ : ℝ) :
    surface30 1 (torusCoordinates30 θ φ) := by
  let r := radius30 θ φ
  let R := outerRadius30 θ
  let S := innerRoot30 θ
  let C := Real.cos θ
  let D := Real.sin θ
  have angle := Real.sin_sq_add_cos_sq θ
  have angle' := Real.sin_sq_add_cos_sq φ
  have radialSign : 0 ≤ (r-S) * (r+1) := by
    have hr : 1 ≤ r := radiusLower30 θ φ
    have hS : S < -1 := innerRootUpper30 θ
    exact mul_nonneg (by linarith) (by linarith)
  have hfactor : 25 - (3 + r*C)^2 - (r*D)^2 = (R-r)*(r-S) := by
    have root := Real.sq_sqrt (show 0 ≤ 16 + 9 * Real.cos θ ^ 2 by positivity)
    change Real.sqrt (16 + 9*C^2)^2 = 16 + 9*C^2 at root
    change D^2+C^2 = 1 at angle
    change 25-(3+r*C)^2-(r*D)^2 =
      (-3*C+Real.sqrt (16+9*C^2)-r)*(r-(-3*C-Real.sqrt (16+9*C^2)))
    calc
      _ = 25 - 9 - 6*r*C - r^2 * (C^2 + D^2) := by ring
      _ = _ := by rw [add_comm, angle]; nlinarith
  have hinner : (r*C)^2+(r*D)^2-1 = (r-1)*(r+1) := by
    change D^2+C^2 = 1 at angle
    calc
      _ = r^2 * (D^2 + C^2) - 1 := by ring
      _ = _ := by rw [angle]; ring
  have hradial : (r-1)*(R-r) = ((R-1)/2)^2 * Real.sin φ ^ 2 := by
    change (1+(R-1)*(1-Real.cos φ)/2-1) *
      (R-(1+(R-1)*(1-Real.cos φ)/2)) = _
    calc
      _ = ((R-1)/2)^2 * (1-Real.cos φ^2) := by ring
      _ = _ := by congr 1; linarith
  unfold surface30 torusCoordinates30
  simp only [Fin.prod_univ_one]
  norm_num
  change (((R-1)/2)*Real.sin φ*Real.sqrt ((r-S)*(r+1)))^2 =
    (25-(3+r*C)^2-(r*D)^2)*((r*C)^2+(r*D)^2-1)
  rw [hfactor, hinner, mul_pow, Real.sq_sqrt radialSign, mul_pow, ← hradial]
  ring

theorem rootFactorsPositive30 (θ φ : ℝ) :
    0 < (radius30 θ φ - innerRoot30 θ) * (radius30 θ φ + 1) := by
  have hR := radiusLower30 θ φ
  have hS := innerRootUpper30 θ
  exact mul_pos (by linarith) (by linarith)

theorem torusCoordinates_contDiff30 (θ φ : ℝ → ℝ)
    (hθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => torusCoordinates30 (θ t) (φ t)) := by
  have hCos : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => Real.cos (θ t)) := by fun_prop
  have hradicand : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun t => 16 + 9 * Real.cos (θ t) ^ 2) := by fun_prop
  have hroot := hradicand.sqrt (fun t => (show 0 < 16 + 9 * Real.cos (θ t) ^ 2 by positivity).ne')
  have hOuter : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => outerRadius30 (θ t)) := by
    unfold outerRadius30
    fun_prop
  have hInner : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => innerRoot30 (θ t)) := by
    unfold innerRoot30
    fun_prop
  have hRadius : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => radius30 (θ t) (φ t)) := by
    unfold radius30
    fun_prop
  have hProduct : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun t => (radius30 (θ t) (φ t) - innerRoot30 (θ t)) * (radius30 (θ t) (φ t) + 1)) := by
    fun_prop
  have hSqrt := hProduct.sqrt (fun t => (rootFactorsPositive30 (θ t) (φ t)).ne')
  unfold torusCoordinates30
  dsimp only
  fun_prop

theorem cosSinPeriod30 {u v : ℝ} (hc : Real.cos u = Real.cos v)
    (hs : Real.sin u = Real.sin v) : ∃ k : ℤ, u = v + (k : ℝ) * (2 * Real.pi) := by
  have h : Real.cos (u-v) = 1 := by
    rw [Real.cos_sub, hc, hs]
    nlinarith [Real.sin_sq_add_cos_sq v]
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp h
  exact ⟨k,by linarith⟩

theorem torusCoordinates_eq30 {θ φ θ' φ' : ℝ} :
    torusCoordinates30 θ φ = torusCoordinates30 θ' φ' ↔
    (∃ j : ℤ, θ = θ' + (j : ℝ) * (2 * Real.pi)) ∧
    (∃ k : ℤ, φ = φ' + (k : ℝ) * (2 * Real.pi)) := by
  constructor
  · intro h
    let r := radius30 θ φ
    let s := radius30 θ' φ'
    have hx : r * Real.cos θ = s * Real.cos θ' := by
      have h₁ := congrArg Prod.fst h
      change 3+r*Real.cos θ = 3+s*Real.cos θ' at h₁
      linarith
    have hy : r * Real.sin θ = s * Real.sin θ' := by
      exact congrArg (fun p : P30 => p.2.1) h
    have norm (x c d : ℝ) (unit : c^2 + d^2 = 1) :
        (x*c)^2+(x*d)^2=x^2 := by
      calc
        _ = x^2*(c^2+d^2) := by ring
        _ = _ := by rw [unit]; ring
    have rPos : 0 < r := lt_of_lt_of_le zero_lt_one (radiusLower30 θ φ)
    have sPos : 0 < s := lt_of_lt_of_le zero_lt_one (radiusLower30 θ' φ')
    have hsq : r^2 = s^2 := by
      rw [← norm r (Real.cos θ) (Real.sin θ) (by linarith [Real.sin_sq_add_cos_sq θ]),
        ← norm s (Real.cos θ') (Real.sin θ') (by linarith [Real.sin_sq_add_cos_sq θ']), hx, hy]
    have hrs : r = s := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
      · exact he
      · linarith
    have hcos : Real.cos θ = Real.cos θ' := by
      rw [← hrs] at hx
      exact mul_left_cancel₀ rPos.ne' hx
    have hsin : Real.sin θ = Real.sin θ' := by
      rw [← hrs] at hy
      exact mul_left_cancel₀ rPos.ne' hy
    have hR : outerRadius30 θ = outerRadius30 θ' := by simp [outerRadius30,hcos]
    have hS : innerRoot30 θ = innerRoot30 θ' := by simp [innerRoot30,hcos]
    have hpos := outerRadiusLower30 θ'
    have hcosφ : Real.cos φ = Real.cos φ' := by
      change 1+(outerRadius30 θ-1)*(1-Real.cos φ)/2 =
        1+(outerRadius30 θ'-1)*(1-Real.cos φ')/2 at hrs
      rw [hR] at hrs
      have hprod : (outerRadius30 θ'-1)*(1-Real.cos φ) =
          (outerRadius30 θ'-1)*(1-Real.cos φ') := by linarith
      have hdiff := mul_left_cancel₀ (show outerRadius30 θ'-1 ≠ 0 by linarith) hprod
      linarith
    have hr' : r = s := by
      simp [r,s,radius30,hR,hcosφ]
    have hz := congrArg (fun p : P30 => p.2.2) h
    change ((outerRadius30 θ-1)/2)*Real.sin φ*Real.sqrt ((r-innerRoot30 θ)*(r+1)) =
      ((outerRadius30 θ'-1)/2)*Real.sin φ'*Real.sqrt ((s-innerRoot30 θ')*(s+1)) at hz
    rw [hR,hS,hr'] at hz
    have hsinφ : Real.sin φ = Real.sin φ' := by
      have hroot := (Real.sqrt_pos.2 (rootFactorsPositive30 θ' φ')).ne'
      have hhalf : (outerRadius30 θ'-1)/2 ≠ 0 := by linarith
      exact mul_left_cancel₀ hhalf (mul_right_cancel₀ hroot hz)
    exact ⟨cosSinPeriod30 hcos hsin, cosSinPeriod30 hcosφ hsinφ⟩
  · rintro ⟨⟨j,rfl⟩,⟨k,rfl⟩⟩
    simp [torusCoordinates30,radius30,outerRadius30,innerRoot30,
      Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]

abbrev Flat30 := ℝ × ℝ

noncomputable def period30 (i j : ℤ) : Flat30 := (3 * (i : ℝ) / 2, (i : ℝ) + 2 * (j : ℝ))

noncomputable def embedFlat30 (v : Flat30) : P30 :=
  let a := 2 * v.1 / 3
  let b := (v.2-a)/2
  torusCoordinates30 (a * (2*Real.pi)) (b * (2*Real.pi))

theorem embedFlat_onSurface30 (v : Flat30) : surface30 1 (embedFlat30 v) :=
  torusCoordinates_onSurface30 _ _

theorem embedFlat_eq30 {v w : Flat30} :
    embedFlat30 v = embedFlat30 w ↔ ∃ i j : ℤ, v = w + period30 i j := by
  let k := 2*Real.pi
  have hk : k ≠ 0 := by dsimp [k]; positivity
  change torusCoordinates30 ((2*v.1/3)*k) (((v.2-2*v.1/3)/2)*k) =
    torusCoordinates30 ((2*w.1/3)*k) (((w.2-2*w.1/3)/2)*k) ↔ _
  rw [torusCoordinates_eq30]
  constructor
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    change (2*v.1/3)*k = (2*w.1/3)*k + (i:ℝ)*k at hi
    change ((v.2-2*v.1/3)/2)*k = ((w.2-2*w.1/3)/2)*k + (j:ℝ)*k at hj
    rw [← add_mul] at hi hj
    have hx := mul_right_cancel₀ hk hi
    have hy := mul_right_cancel₀ hk hj
    refine ⟨i,j,Prod.ext ?_ ?_⟩
    · change v.1 = w.1 + 3*(i:ℝ)/2
      linarith
    · change v.2 = w.2 + ((i:ℝ)+2*(j:ℝ))
      linarith
  · rintro ⟨i,j,rfl⟩
    refine ⟨⟨i,?_⟩,⟨j,?_⟩⟩
    · change (2*(w.1+3*(i:ℝ)/2)/3)*k = (2*w.1/3)*k + (i:ℝ)*k
      ring
    · change ((w.2+((i:ℝ)+2*(j:ℝ))-2*(w.1+3*(i:ℝ)/2)/3)/2)*k =
        ((w.2-2*w.1/3)/2)*k + (j:ℝ)*k
      ring

noncomputable def rotate30 (v : Flat30) : Flat30 :=
  (-v.1/2-3*v.2/4, v.1-v.2/2)

theorem rotate_period30 (i j : ℤ) :
    rotate30 (period30 i j) = period30 (-i-j) i := by
  ext <;> simp [rotate30,period30] <;> ring

theorem rotate_order30 (v : Flat30) : rotate30 (rotate30 (rotate30 v)) = v := by
  ext <;> simp [rotate30] <;> ring

def curve30 (start control finish : Flat30) (t : ℝ) : Flat30 :=
  (1-t)^2 • start + (2*(1-t)*t) • control + t^2 • finish

noncomputable def controls30 (a b : Fin 3) : Flat30 × Flat30 × Flat30 :=
  let start : Flat30 := (0,-1/4)
  let base : Flat30 × Flat30 × Flat30 :=
    if b = 0 then (start,(-4/5,0),(-1/2,1))
    else if b = 1 then (start,(0,-9/8),(0,-2))
    else (start,(4/5,0),(1/2,1))
  if a = 0 then base
  else if a = 1 then (rotate30 base.1, rotate30 base.2.1, rotate30 base.2.2)
  else (rotate30 (rotate30 base.1), rotate30 (rotate30 base.2.1), rotate30 (rotate30 base.2.2))

noncomputable def flatArc30 (a b : Fin 3) (t : ℝ) : Flat30 :=
  let v := controls30 a b
  curve30 v.1 v.2.1 v.2.2 t

noncomputable def flatVertex30 (v : Fin 6) : Flat30 :=
  ![(0,-1/4), (3/16,1/8), (-3/16,1/8), (-1/2,1), (0,0), (1/2,1)] v

private theorem curveSmooth30 (start control finish : Flat30) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (curve30 start control finish) := by
  unfold curve30
  fun_prop

theorem arcSmooth30 (a b : Fin 3) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => embedFlat30 (flatArc30 a b t)) := by
  have h := curveSmooth30 (controls30 a b).1 (controls30 a b).2.1 (controls30 a b).2.2
  change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (flatArc30 a b) at h
  unfold embedFlat30
  dsimp only
  apply torusCoordinates_contDiff30 <;> fun_prop

noncomputable def radialProjection30 (p : P30) : ℝ :=
  Real.sqrt ((p.1-3)^2+p.2.1^2)

noncomputable def angleProjection30 (p : P30) : ℝ × ℝ :=
  ((p.1-3)/radialProjection30 p, p.2.1/radialProjection30 p)

noncomputable def outerProjection30 (p : P30) : ℝ :=
  let c := (angleProjection30 p).1
  (-3 : ℝ)*c + Real.sqrt (16+9*c^2)

noncomputable def innerProjection30 (p : P30) : ℝ :=
  let c := (angleProjection30 p).1
  (-3 : ℝ)*c - Real.sqrt (16+9*c^2)

noncomputable def tubeProjection30 (p : P30) : ℝ × ℝ :=
  let r := radialProjection30 p
  let R := outerProjection30 p
  let S := innerProjection30 p
  (1-2*(r-1)/(R-1), p.2.2/((R-1)/2*Real.sqrt ((r-S)*(r+1))))

theorem radialProjection_identity30 (θ φ : ℝ) :
    radialProjection30 (torusCoordinates30 θ φ) = radius30 θ φ := by
  let r := radius30 θ φ
  change Real.sqrt ((3+r*Real.cos θ-3)^2+(r*Real.sin θ)^2) = r
  have unit : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [show (3+r*Real.cos θ-3)^2+(r*Real.sin θ)^2 =
    r^2*(Real.cos θ^2+Real.sin θ^2) by ring, unit,mul_one]
  exact Real.sqrt_sq (by have h := radiusLower30 θ φ; linarith)

theorem angleProjection_identity30 (θ φ : ℝ) :
    angleProjection30 (torusCoordinates30 θ φ) = (Real.cos θ,Real.sin θ) := by
  have hr : radius30 θ φ ≠ 0 := by
    have h := radiusLower30 θ φ
    linarith
  unfold angleProjection30
  rw [radialProjection_identity30]
  apply Prod.ext
  · change (3 + radius30 θ φ * Real.cos θ - 3)/radius30 θ φ = Real.cos θ
    apply (div_eq_iff hr).2
    ring
  · change (radius30 θ φ * Real.sin θ)/radius30 θ φ = Real.sin θ
    apply (div_eq_iff hr).2
    ring

theorem outerProjection_identity30 (θ φ : ℝ) :
    outerProjection30 (torusCoordinates30 θ φ) = outerRadius30 θ := by
  unfold outerProjection30
  rw [angleProjection_identity30]
  rfl

theorem innerProjection_identity30 (θ φ : ℝ) :
    innerProjection30 (torusCoordinates30 θ φ) = innerRoot30 θ := by
  unfold innerProjection30
  rw [angleProjection_identity30]
  rfl

theorem tubeProjection_identity30 (θ φ : ℝ) :
    tubeProjection30 (torusCoordinates30 θ φ) = (Real.cos φ,Real.sin φ) := by
  have houter := outerRadiusLower30 θ
  have hR : outerRadius30 θ - 1 ≠ 0 := by linarith
  have hroot : Real.sqrt ((radius30 θ φ-innerRoot30 θ)*(radius30 θ φ+1)) ≠ 0 :=
    (Real.sqrt_pos.2 (rootFactorsPositive30 θ φ)).ne'
  unfold tubeProjection30
  rw [radialProjection_identity30,outerProjection_identity30,innerProjection_identity30]
  apply Prod.ext
  · change 1-2*(radius30 θ φ-1)/(outerRadius30 θ-1) = Real.cos φ
    unfold radius30
    field_simp [hR]
    ring
  · change ((outerRadius30 θ-1)/2*Real.sin φ*
      Real.sqrt ((radius30 θ φ-innerRoot30 θ)*(radius30 θ φ+1))) /
      ((outerRadius30 θ-1)/2*Real.sqrt ((radius30 θ φ-innerRoot30 θ)*(radius30 θ φ+1))) = Real.sin φ
    field_simp [hR,hroot]

theorem projectionsDifferentiable30 (θ φ : ℝ) :
    DifferentiableAt ℝ angleProjection30 (torusCoordinates30 θ φ) ∧
    DifferentiableAt ℝ tubeProjection30 (torusCoordinates30 θ φ) := by
  let p := torusCoordinates30 θ φ
  have hr : 0 < radialProjection30 p := by
    change 0 < radialProjection30 (torusCoordinates30 θ φ)
    rw [radialProjection_identity30]
    exact lt_of_lt_of_le zero_lt_one (radiusLower30 θ φ)
  have hrad : 0 < (p.1-3)^2+p.2.1^2 := Real.sqrt_pos.mp hr
  have hd : DifferentiableAt ℝ radialProjection30 p := by
    unfold radialProjection30
    exact (show DifferentiableAt ℝ (fun z : P30 => (z.1-3)^2+z.2.1^2) p by fun_prop).sqrt hrad.ne'
  have hang : DifferentiableAt ℝ angleProjection30 p := by
    unfold angleProjection30
    apply DifferentiableAt.prodMk
    · simp only [div_eq_mul_inv]
      exact (show DifferentiableAt ℝ (fun z : P30 => z.1-3) p by fun_prop).mul (hd.inv hr.ne')
    · simp only [div_eq_mul_inv]
      exact (show DifferentiableAt ℝ (fun z : P30 => z.2.1) p by fun_prop).mul (hd.inv hr.ne')
  have hc : DifferentiableAt ℝ (fun z => (angleProjection30 z).1) p := hang.fst
  have hv : 0 < 16+9*(angleProjection30 p).1^2 := by positivity
  have hsqrt : DifferentiableAt ℝ (fun z => Real.sqrt (16+9*(angleProjection30 z).1^2)) p :=
    (show DifferentiableAt ℝ (fun z => 16+9*(angleProjection30 z).1^2) p by fun_prop).sqrt hv.ne'
  have houter : DifferentiableAt ℝ outerProjection30 p := by
    unfold outerProjection30
    exact (hc.const_mul (-3)).add hsqrt
  have hinner : DifferentiableAt ℝ innerProjection30 p := by
    unfold innerProjection30
    exact (hc.const_mul (-3)).sub hsqrt
  have hopen : 0 < outerProjection30 p - 1 := by
    change 0 < outerProjection30 (torusCoordinates30 θ φ) - 1
    rw [outerProjection_identity30]
    linarith [outerRadiusLower30 θ]
  have hweight : 0 < (radialProjection30 p-innerProjection30 p)*(radialProjection30 p+1) := by
    change 0 < (radialProjection30 (torusCoordinates30 θ φ) -
      innerProjection30 (torusCoordinates30 θ φ)) * (radialProjection30 (torusCoordinates30 θ φ)+1)
    rw [radialProjection_identity30,innerProjection_identity30]
    exact rootFactorsPositive30 θ φ
  have hw : DifferentiableAt ℝ
      (fun z => Real.sqrt ((radialProjection30 z-innerProjection30 z)*(radialProjection30 z+1))) p :=
    (show DifferentiableAt ℝ
      (fun z => (radialProjection30 z-innerProjection30 z)*(radialProjection30 z+1)) p by fun_prop).sqrt hweight.ne'
  refine ⟨hang,?_⟩
  change DifferentiableAt ℝ tubeProjection30 p
  unfold tubeProjection30
  dsimp only
  apply DifferentiableAt.prodMk
  · simp only [div_eq_mul_inv]
    apply DifferentiableAt.const_sub
    exact (show DifferentiableAt ℝ (fun z => 2*(radialProjection30 z-1)) p by fun_prop).mul
      ((show DifferentiableAt ℝ (fun z => outerProjection30 z-1) p by fun_prop).inv hopen.ne')
  · simp only [div_eq_mul_inv]
    have hden : DifferentiableAt ℝ
        (fun z => (outerProjection30 z-1)*(2:ℝ)⁻¹*
          Real.sqrt ((radialProjection30 z-innerProjection30 z)*(radialProjection30 z+1))) p := by
      fun_prop
    have hden0 : (outerProjection30 p-1)*(2:ℝ)⁻¹*
        Real.sqrt ((radialProjection30 p-innerProjection30 p)*(radialProjection30 p+1)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hopen.ne' (by norm_num)) (Real.sqrt_pos.2 hweight).ne'
    exact (show DifferentiableAt ℝ (fun z : P30 => z.2.2) p by fun_prop).mul
      (hden.inv hden0)

private theorem projectedTangent30
    {g h : ℝ → P30} {a b : ℝ → ℝ} {t u factor : ℝ}
    (proj : P30 → ℝ × ℝ)
    (dg : DifferentiableAt ℝ g t) (dh : DifferentiableAt ℝ h u)
    (da : DifferentiableAt ℝ a t) (db : DifferentiableAt ℝ b u)
    (dp : DifferentiableAt ℝ proj (g t))
    (pga : ∀ s, proj (g s) = (Real.cos (a s),Real.sin (a s)))
    (phb : ∀ s, proj (h s) = (Real.cos (b s),Real.sin (b s)))
    (cross : g t = h u) (parallel : deriv g t = factor • deriv h u) :
    deriv a t = factor * deriv b u := by
  let D := fderiv ℝ proj (g t)
  have Dg : HasFDerivAt proj D (g t) := dp.hasFDerivAt
  have Dh : HasFDerivAt proj D (h u) := cross ▸ Dg
  have ca : HasDerivAt (fun s => Real.cos (a s))
      (-Real.sin (a t)*deriv a t) t := (Real.hasDerivAt_cos (a t)).comp t da.hasDerivAt
  have sa : HasDerivAt (fun s => Real.sin (a s))
      (Real.cos (a t)*deriv a t) t := (Real.hasDerivAt_sin (a t)).comp t da.hasDerivAt
  have cb : HasDerivAt (fun s => Real.cos (b s))
      (-Real.sin (b u)*deriv b u) u := (Real.hasDerivAt_cos (b u)).comp u db.hasDerivAt
  have sb : HasDerivAt (fun s => Real.sin (b s))
      (Real.cos (b u)*deriv b u) u := (Real.hasDerivAt_sin (b u)).comp u db.hasDerivAt
  have e1 : proj ∘ g = fun s => (Real.cos (a s),Real.sin (a s)) := funext pga
  have e2 : proj ∘ h = fun s => (Real.cos (b s),Real.sin (b s)) := funext phb
  have pp1 := Dg.comp_hasDerivAt t dg.hasDerivAt
  have pp2 := Dh.comp_hasDerivAt u dh.hasDerivAt
  rw [e1] at pp1
  rw [e2] at pp2
  have pg := (HasDerivAt.prodMk ca sa).unique pp1
  have ph := (HasDerivAt.prodMk cb sb).unique pp2
  have pt : (-Real.sin (a t) * deriv a t,Real.cos (a t)*deriv a t) =
      factor • (-Real.sin (b u)*deriv b u,Real.cos (b u)*deriv b u) := by
    rw [pg,ph,parallel,map_smul]
  have vertices : (Real.cos (a t),Real.sin (a t)) = (Real.cos (b u),Real.sin (b u)) :=
    (pga t).symm.trans ((congrArg proj cross).trans (phb u))
  have hc := congrArg Prod.fst vertices
  have hs := congrArg Prod.snd vertices
  change Real.cos (a t) = Real.cos (b u) at hc
  change Real.sin (a t) = Real.sin (b u) at hs
  by_cases hsin : Real.sin (a t) = 0
  · have hcos : Real.cos (a t) ≠ 0 := by
      intro hz
      have unit := Real.sin_sq_add_cos_sq (a t)
      rw [hsin,hz] at unit
      norm_num at unit
    have e := congrArg Prod.snd pt
    change Real.cos (a t)*deriv a t = factor*(Real.cos (b u)*deriv b u) at e
    rw [← hc, mul_left_comm factor] at e
    exact mul_left_cancel₀ hcos e
  · have e := congrArg Prod.fst pt
    change -Real.sin (a t)*deriv a t = factor*(-Real.sin (b u)*deriv b u) at e
    rw [← hs,mul_left_comm factor] at e
    exact mul_left_cancel₀ (neg_ne_zero.2 hsin) e

theorem torusParallelTransfer30 {a b c d : ℝ → ℝ} {t u factor : ℝ}
    (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a)
    (hb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b)
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c)
    (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (meet : torusCoordinates30 (a t) (b t) = torusCoordinates30 (c u) (d u))
    (parallel : deriv (fun s => torusCoordinates30 (a s) (b s)) t =
      factor • deriv (fun s => torusCoordinates30 (c s) (d s)) u) :
    deriv a t = factor * deriv c u ∧ deriv b t = factor * deriv d u := by
  have gSmooth := torusCoordinates_contDiff30 a b ha hb
  have hSmooth := torusCoordinates_contDiff30 c d hc hd
  have dg := (gSmooth.differentiable (by simp)).differentiableAt (x := t)
  have dh := (hSmooth.differentiable (by simp)).differentiableAt (x := u)
  have projections := projectionsDifferentiable30 (a t) (b t)
  exact ⟨
    projectedTangent30 angleProjection30 dg dh
      (ha.differentiable (by simp)).differentiableAt (hc.differentiable (by simp)).differentiableAt
      projections.1 (fun s => angleProjection_identity30 _ _)
      (fun s => angleProjection_identity30 _ _) meet parallel,
    projectedTangent30 tubeProjection30 dg dh
      (hb.differentiable (by simp)).differentiableAt (hd.differentiable (by simp)).differentiableAt
      projections.2 (fun s => tubeProjection_identity30 _ _)
      (fun s => tubeProjection_identity30 _ _) meet parallel⟩

theorem flatParallelTransfer30 {v w : ℝ → Flat30} {t u factor : ℝ}
    (hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v)
    (hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w)
    (meet : embedFlat30 (v t) = embedFlat30 (w u))
    (parallel : deriv (fun s => embedFlat30 (v s)) t =
      factor • deriv (fun s => embedFlat30 (w s)) u) :
    deriv v t = factor • deriv w u := by
  let horizontal (f : ℝ → Flat30) (s : ℝ) := 2*(f s).1/3*(2*Real.pi)
  let vertical (f : ℝ → Flat30) (s : ℝ) := ((f s).2-2*(f s).1/3)/2*(2*Real.pi)
  have h (f : ℝ → Flat30) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (horizontal f) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (vertical f) := by
    dsimp [horizontal,vertical]
    constructor <;> fun_prop
  have hangle :=
    torusParallelTransfer30 (a := horizontal v) (b := vertical v)
      (c := horizontal w) (d := vertical w)
      (h v hv).1 (h v hv).2 (h w hw).1 (h w hw).2 meet parallel
  have derivFormula (f : ℝ → Flat30) (s : ℝ) (hf : DifferentiableAt ℝ f s) :
      deriv (horizontal f) s = 2*(deriv f s).1/3*(2*Real.pi) ∧
      deriv (vertical f) s = ((deriv f s).2-2*(deriv f s).1/3)/2*(2*Real.pi) := by
    have f1 : HasDerivAt (fun z => (f z).1) (deriv f s).1 s := hf.hasDerivAt.fst
    have f2 : HasDerivAt (fun z => (f z).2) (deriv f s).2 s := hf.hasDerivAt.snd
    refine ⟨?_,?_⟩
    · exact (((f1.const_mul 2).div_const 3).mul_const (2*Real.pi)).deriv
    · exact (((f2.sub ((f1.const_mul 2).div_const 3)).div_const 2).mul_const (2*Real.pi)).deriv
  have vEq := derivFormula v t (hv.differentiable (by simp)).differentiableAt
  have wEq := derivFormula w u (hw.differentiable (by simp)).differentiableAt
  have hx := hangle.1
  have hy := hangle.2
  rw [vEq.1,wEq.1] at hx
  rw [vEq.2,wEq.2] at hy
  have piNonzero : (2:ℝ)*Real.pi ≠ 0 := by positivity
  have hx' : (deriv v t).1 = factor*(deriv w u).1 := by
    apply mul_right_cancel₀ piNonzero
    linear_combination (3/2:ℝ)*hx
  apply Prod.ext
  · exact hx'
  · change (deriv v t).2 = factor*(deriv w u).2
    apply mul_right_cancel₀ piNonzero
    rw [hx'] at hy
    linear_combination 2*hy

theorem excludeA1A2Shift130 (x y : ℝ) (hleft : 0 ≤ x) (hright : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hx : (11 / 10 : ℝ) * x^2 + (-8 / 5 : ℝ) * x^1 = 0)
    (hy : (3 / 4 : ℝ) * x^2 + (1 / 2 : ℝ) * x^1 + (7 / 4 : ℝ) * y^1 + (-2 : ℝ) = 0) : False := by
  have other : y = (-3 / 7 : ℝ) * x^2 + (-2 / 7 : ℝ) * x + (8 / 7 : ℝ) := by linear_combination (4 / 7 : ℝ) * hy
  have resultant : (-77 / 40 : ℝ) * x^2 + (14 / 5 : ℝ) * x^1 = 0 := by
    linear_combination (-7 / 4 : ℝ) * hx - (0 : ℝ) * hy
  rw [other] at hy0 hy1

  have root : (-77 / 40 : ℝ) * x^2 + (14 / 5 : ℝ) * x = 0 := by linear_combination resultant
  have rangeLow := hy0
  have rangeHigh := hy1
  by_cases hsplit : x ≤ (1 / 2 : ℝ)
  · have hright := hsplit
    by_cases hsplit : x ≤ (1 / 4 : ℝ)
    · have hright := hsplit
      have hpos : 0 < (-3 / 7 : ℝ) * x^2 + (-2 / 7 : ℝ) * x + (1 / 7 : ℝ) := by
        have hL : 0 ≤ (x - (0 : ℝ)) := sub_nonneg.mpr hleft
        have hR : 0 ≤ ((1 / 4 : ℝ) - x) := sub_nonneg.mpr hright
        rcases eq_or_lt_of_le hleft with he | he
        · rw [← he]
          norm_num
        · have hL' : 0 < (x - (0 : ℝ)) := sub_pos.mpr he
          rw [show (-3 / 7 : ℝ) * x^2 + (-2 / 7 : ℝ) * x + (1 / 7 : ℝ) = (5 / 7 : ℝ) * (x - (0 : ℝ))^2 * ((1 / 4 : ℝ) - x)^0 + ((24 / 7 : ℝ) * (x - (0 : ℝ))^1 * ((1 / 4 : ℝ) - x)^1 + (16 / 7 : ℝ) * (x - (0 : ℝ))^0 * ((1 / 4 : ℝ) - x)^2) by ring]
          exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
      linarith only [hpos, rangeHigh]
    · have hleft : (1 / 4 : ℝ) ≤ x := le_of_lt (lt_of_not_ge hsplit)
      have hpos : 0 < (-77 / 40 : ℝ) * x^2 + (14 / 5 : ℝ) * x := by
        have hL : 0 ≤ (x - (1 / 4 : ℝ)) := sub_nonneg.mpr hleft
        have hR : 0 ≤ ((1 / 2 : ℝ) - x) := sub_nonneg.mpr hright
        rcases eq_or_lt_of_le hleft with he | he
        · rw [← he]
          norm_num
        · have hL' : 0 < (x - (1 / 4 : ℝ)) := sub_pos.mpr he
          rw [show (-77 / 40 : ℝ) * x^2 + (14 / 5 : ℝ) * x = (147 / 10 : ℝ) * (x - (1 / 4 : ℝ))^2 * ((1 / 2 : ℝ) - x)^0 + ((259 / 10 : ℝ) * (x - (1 / 4 : ℝ))^1 * ((1 / 2 : ℝ) - x)^1 + (371 / 40 : ℝ) * (x - (1 / 4 : ℝ))^0 * ((1 / 2 : ℝ) - x)^2) by ring]
          exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
      linarith only [hpos, root]
  · have hleft : (1 / 2 : ℝ) ≤ x := le_of_lt (lt_of_not_ge hsplit)
    have hpos : 0 < (-77 / 40 : ℝ) * x^2 + (14 / 5 : ℝ) * x := by
      have hL : 0 ≤ (x - (1 / 2 : ℝ)) := sub_nonneg.mpr hleft
      have hR : 0 ≤ ((1 : ℝ) - x) := sub_nonneg.mpr hright
      rcases eq_or_lt_of_le hleft with he | he
      · rw [← he]
        norm_num
      · have hL' : 0 < (x - (1 / 2 : ℝ)) := sub_pos.mpr he
        rw [show (-77 / 40 : ℝ) * x^2 + (14 / 5 : ℝ) * x = (7 / 2 : ℝ) * (x - (1 / 2 : ℝ))^2 * ((1 : ℝ) - x)^0 + ((91 / 10 : ℝ) * (x - (1 / 2 : ℝ))^1 * ((1 : ℝ) - x)^1 + (147 / 40 : ℝ) * (x - (1 / 2 : ℝ))^0 * ((1 : ℝ) - x)^2) by ring]
        exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    linarith only [hpos, root]

theorem excludeA1A3Shift130 (x y : ℝ) (hleft : 0 ≤ x) (hright : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hx : (11 / 10 : ℝ) * x^2 + (-8 / 5 : ℝ) * x^1 + (11 / 10 : ℝ) * y^2 + (-8 / 5 : ℝ) * y^1 + (3 / 2 : ℝ) = 0)
    (hy : (3 / 4 : ℝ) * x^2 + (1 / 2 : ℝ) * x^1 + (-3 / 4 : ℝ) * y^2 + (-1 / 2 : ℝ) * y^1 + (1 : ℝ) = 0) : False := by
  have other : y = (33 / 35 : ℝ) * x^2 + (-13 / 35 : ℝ) * x + (89 / 70 : ℝ) := by linear_combination (-3 / 7 : ℝ) * hx - (22 / 35 : ℝ) * hy
  have resultant : (-13 / 20 : ℝ) * x^2 + (-8 / 5 : ℝ) * x^1 + (7 / 4 : ℝ) * y^2 + (-17 / 20 : ℝ) = 0 := by
    linear_combination (1 / 2 : ℝ) * hx - (8 / 5 : ℝ) * hy
  rw [other] at hy0 hy1
  try rw [other] at resultant
  have root : (1089 / 700 : ℝ) * x^4 + (-429 / 350 : ℝ) * x^3 + (2651 / 700 : ℝ) * x^2 + (-2277 / 700 : ℝ) * x + (5541 / 2800 : ℝ) = 0 := by linear_combination resultant
  have rangeLow := hy0
  have rangeHigh := hy1
  have hpos : 0 < (1089 / 700 : ℝ) * x^4 + (-429 / 350 : ℝ) * x^3 + (2651 / 700 : ℝ) * x^2 + (-2277 / 700 : ℝ) * x + (5541 / 2800 : ℝ) := by
    have hL : 0 ≤ (x - (0 : ℝ)) := sub_nonneg.mpr hleft
    have hR : 0 ≤ ((1 : ℝ) - x) := sub_nonneg.mpr hright
    rcases eq_or_lt_of_le hleft with he | he
    · rw [← he]
      norm_num
    · have hL' : 0 < (x - (0 : ℝ)) := sub_pos.mpr he
      rw [show (1089 / 700 : ℝ) * x^4 + (-429 / 350 : ℝ) * x^3 + (2651 / 700 : ℝ) * x^2 + (-2277 / 700 : ℝ) * x + (5541 / 2800 : ℝ) = (7961 / 2800 : ℝ) * (x - (0 : ℝ))^4 * ((1 : ℝ) - x)^0 + ((1577 / 350 : ℝ) * (x - (0 : ℝ))^3 * ((1 : ℝ) - x)^1 + (8263 / 1400 : ℝ) * (x - (0 : ℝ))^2 * ((1 : ℝ) - x)^2 + (816 / 175 : ℝ) * (x - (0 : ℝ))^1 * ((1 : ℝ) - x)^3 + (5541 / 2800 : ℝ) * (x - (0 : ℝ))^0 * ((1 : ℝ) - x)^4) by ring]
      exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  linarith only [hpos, root]

theorem excludeA1A3Shift230 (x y : ℝ) (hleft : 0 ≤ x) (hright : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hx : (11 / 10 : ℝ) * x^2 + (-8 / 5 : ℝ) * x^1 + (11 / 10 : ℝ) * y^2 + (-8 / 5 : ℝ) * y^1 + (3 / 2 : ℝ) = 0)
    (hy : (3 / 4 : ℝ) * x^2 + (1 / 2 : ℝ) * x^1 + (-3 / 4 : ℝ) * y^2 + (-1 / 2 : ℝ) * y^1 + (-1 : ℝ) = 0) : False := by
  have other : y = (33 / 35 : ℝ) * x^2 + (-13 / 35 : ℝ) * x + (1 / 70 : ℝ) := by linear_combination (-3 / 7 : ℝ) * hx - (22 / 35 : ℝ) * hy
  have resultant : (-13 / 20 : ℝ) * x^2 + (-8 / 5 : ℝ) * x^1 + (7 / 4 : ℝ) * y^2 + (47 / 20 : ℝ) = 0 := by
    linear_combination (1 / 2 : ℝ) * hx - (8 / 5 : ℝ) * hy
  rw [other] at hy0 hy1
  try rw [other] at resultant
  have root : (1089 / 700 : ℝ) * x^4 + (-429 / 350 : ℝ) * x^3 + (-253 / 700 : ℝ) * x^2 + (-1133 / 700 : ℝ) * x + (6581 / 2800 : ℝ) = 0 := by linear_combination resultant
  have rangeLow := hy0
  have rangeHigh := hy1
  have hpos : 0 < (1089 / 700 : ℝ) * x^4 + (-429 / 350 : ℝ) * x^3 + (-253 / 700 : ℝ) * x^2 + (-1133 / 700 : ℝ) * x + (6581 / 2800 : ℝ) := by
    have hL : 0 ≤ (x - (0 : ℝ)) := sub_nonneg.mpr hleft
    have hR : 0 ≤ ((1 : ℝ) - x) := sub_nonneg.mpr hright
    rcases eq_or_lt_of_le hleft with he | he
    · rw [← he]
      norm_num
    · have hL' : 0 < (x - (0 : ℝ)) := sub_pos.mpr he
      rw [show (1089 / 700 : ℝ) * x^4 + (-429 / 350 : ℝ) * x^3 + (-253 / 700 : ℝ) * x^2 + (-1133 / 700 : ℝ) * x + (6581 / 2800 : ℝ) = (1961 / 2800 : ℝ) * (x - (0 : ℝ))^4 * ((1 : ℝ) - x)^0 + ((909 / 350 : ℝ) * (x - (0 : ℝ))^3 * ((1 : ℝ) - x)^1 + (1777 / 200 : ℝ) * (x - (0 : ℝ))^2 * ((1 : ℝ) - x)^2 + (1362 / 175 : ℝ) * (x - (0 : ℝ))^1 * ((1 : ℝ) - x)^3 + (6581 / 2800 : ℝ) * (x - (0 : ℝ))^0 * ((1 : ℝ) - x)^4) by ring]
      exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  linarith only [hpos, root]

theorem excludeA1B1Shift130 (x y : ℝ) (hleft : 0 ≤ x) (hright : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hx : (11 / 10 : ℝ) * x^2 + (-8 / 5 : ℝ) * x^1 + (89 / 80 : ℝ) * y^2 + (-17 / 40 : ℝ) * y^1 + (-3 / 16 : ℝ) = 0)
    (hy : (3 / 4 : ℝ) * x^2 + (1 / 2 : ℝ) * x^1 + (-29 / 40 : ℝ) * y^2 + (37 / 20 : ℝ) * y^1 + (-3 / 8 : ℝ) = 0) : False := by
  have other : y = (-373 / 400 : ℝ) * x^2 + (69 / 200 : ℝ) * x + (177 / 560 : ℝ) := by linear_combination (29 / 70 : ℝ) * hx - (-89 / 140 : ℝ) * hy
  have resultant : (-1883 / 800 : ℝ) * x^2 + (1099 / 400 : ℝ) * x^1 + (-7 / 4 : ℝ) * y^2 + (81 / 160 : ℝ) = 0 := by
    linear_combination (-37 / 20 : ℝ) * hx - (17 / 40 : ℝ) * hy
  rw [other] at hy0 hy1
  try rw [other] at resultant
  have root : (-973903 / 640000 : ℝ) * x^4 + (180159 / 160000 : ℝ) * x^3 + (-489749 / 320000 : ℝ) * x^2 + (75707 / 32000 : ℝ) * x + (59391 / 179200 : ℝ) = 0 := by linear_combination resultant
  have rangeLow := hy0
  have rangeHigh := hy1
  have hpos : 0 < (-973903 / 640000 : ℝ) * x^4 + (180159 / 160000 : ℝ) * x^3 + (-489749 / 320000 : ℝ) * x^2 + (75707 / 32000 : ℝ) * x + (59391 / 179200 : ℝ) := by
    have hL : 0 ≤ (x - (0 : ℝ)) := sub_nonneg.mpr hleft
    have hR : 0 ≤ ((1 : ℝ) - x) := sub_nonneg.mpr hright
    rcases eq_or_lt_of_le hleft with he | he
    · rw [← he]
      norm_num
    · have hL' : 0 < (x - (0 : ℝ)) := sub_pos.mpr he
      rw [show (-973903 / 640000 : ℝ) * x^4 + (180159 / 160000 : ℝ) * x^3 + (-489749 / 320000 : ℝ) * x^2 + (75707 / 32000 : ℝ) * x + (59391 / 179200 : ℝ) = (2159 / 2800 : ℝ) * (x - (0 : ℝ))^4 * ((1 : ℝ) - x)^0 + ((22709 / 3500 : ℝ) * (x - (0 : ℝ))^3 * ((1 : ℝ) - x)^1 + (2115569 / 280000 : ℝ) * (x - (0 : ℝ))^2 * ((1 : ℝ) - x)^2 + (103363 / 28000 : ℝ) * (x - (0 : ℝ))^1 * ((1 : ℝ) - x)^3 + (59391 / 179200 : ℝ) * (x - (0 : ℝ))^0 * ((1 : ℝ) - x)^4) by ring]
      exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  linarith only [hpos, root]

theorem excludeA2A3Shift130 (x y : ℝ) (hleft : 0 ≤ x) (hright : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hx : (11 / 10 : ℝ) * y^2 + (-8 / 5 : ℝ) * y^1 = 0)
    (hy : (-7 / 4 : ℝ) * x^1 + (-3 / 4 : ℝ) * y^2 + (-1 / 2 : ℝ) * y^1 + (2 : ℝ) = 0) : False := by
  have other : y = (-11 / 10 : ℝ) * x + (44 / 35 : ℝ) := by linear_combination (-3 / 7 : ℝ) * hx - (22 / 35 : ℝ) * hy
  have resultant : (14 / 5 : ℝ) * x^1 + (7 / 4 : ℝ) * y^2 + (-16 / 5 : ℝ) = 0 := by
    linear_combination (1 / 2 : ℝ) * hx - (8 / 5 : ℝ) * hy
  rw [other] at hy0 hy1
  try rw [other] at resultant
  have root : (847 / 400 : ℝ) * x^2 + (-51 / 25 : ℝ) * x + (-76 / 175 : ℝ) = 0 := by linear_combination resultant
  have rangeLow := hy0
  have rangeHigh := hy1
  have hpos : 0 < (-847 / 400 : ℝ) * x^2 + (51 / 25 : ℝ) * x + (76 / 175 : ℝ) := by
    have hL : 0 ≤ (x - (0 : ℝ)) := sub_nonneg.mpr hleft
    have hR : 0 ≤ ((1 : ℝ) - x) := sub_nonneg.mpr hright
    rcases eq_or_lt_of_le hleft with he | he
    · rw [← he]
      norm_num
    · have hL' : 0 < (x - (0 : ℝ)) := sub_pos.mpr he
      rw [show (-847 / 400 : ℝ) * x^2 + (51 / 25 : ℝ) * x + (76 / 175 : ℝ) = (999 / 2800 : ℝ) * (x - (0 : ℝ))^2 * ((1 : ℝ) - x)^0 + ((509 / 175 : ℝ) * (x - (0 : ℝ))^1 * ((1 : ℝ) - x)^1 + (76 / 175 : ℝ) * (x - (0 : ℝ))^0 * ((1 : ℝ) - x)^2) by ring]
      exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  linarith only [hpos, root]

theorem excludeA2B1Shift130 (x y : ℝ) (hleft : 0 ≤ x) (hright : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hx : (89 / 80 : ℝ) * y^2 + (-17 / 40 : ℝ) * y^1 + (-3 / 16 : ℝ) = 0)
    (hy : (-7 / 4 : ℝ) * x^1 + (-29 / 40 : ℝ) * y^2 + (37 / 20 : ℝ) * y^1 + (13 / 8 : ℝ) = 0) : False := by
  have other : y = (89 / 80 : ℝ) * x + (-107 / 112 : ℝ) := by linear_combination (29 / 70 : ℝ) * hx - (-89 / 140 : ℝ) * hy
  have resultant : (119 / 160 : ℝ) * x^1 + (-7 / 4 : ℝ) * y^2 + (-11 / 32 : ℝ) = 0 := by
    linear_combination (-37 / 20 : ℝ) * hx - (17 / 40 : ℝ) * hy
  rw [other] at hy0 hy1
  try rw [other] at resultant
  have root : (-55447 / 25600 : ℝ) * x^2 + (11427 / 2560 : ℝ) * x + (-13913 / 7168 : ℝ) = 0 := by linear_combination resultant
  have rangeLow := hy0
  have rangeHigh := hy1
  by_cases hsplit : x ≤ (1 / 2 : ℝ)
  · have hright := hsplit
    have hpos : 0 < (55447 / 25600 : ℝ) * x^2 + (-11427 / 2560 : ℝ) * x + (13913 / 7168 : ℝ) := by
      have hL : 0 ≤ (x - (0 : ℝ)) := sub_nonneg.mpr hleft
      have hR : 0 ≤ ((1 / 2 : ℝ) - x) := sub_nonneg.mpr hright
      rcases eq_or_lt_of_le hleft with he | he
      · rw [← he]
        norm_num
      · have hL' : 0 < (x - (0 : ℝ)) := sub_pos.mpr he
        rw [show (55447 / 25600 : ℝ) * x^2 + (-11427 / 2560 : ℝ) * x + (13913 / 7168 : ℝ) = (179649 / 179200 : ℝ) * (x - (0 : ℝ))^2 * ((1 / 2 : ℝ) - x)^0 + ((59141 / 8960 : ℝ) * (x - (0 : ℝ))^1 * ((1 / 2 : ℝ) - x)^1 + (13913 / 1792 : ℝ) * (x - (0 : ℝ))^0 * ((1 / 2 : ℝ) - x)^2) by ring]
        exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    linarith only [hpos, root]
  · have hleft : (1 / 2 : ℝ) ≤ x := le_of_lt (lt_of_not_ge hsplit)
    by_cases hsplit : x ≤ (3 / 4 : ℝ)
    · have hright := hsplit
      have hpos : 0 < (-89 / 80 : ℝ) * x + (107 / 112 : ℝ) := by
        have hL : 0 ≤ (x - (1 / 2 : ℝ)) := sub_nonneg.mpr hleft
        have hR : 0 ≤ ((3 / 4 : ℝ) - x) := sub_nonneg.mpr hright
        rcases eq_or_lt_of_le hleft with he | he
        · rw [← he]
          norm_num
        · have hL' : 0 < (x - (1 / 2 : ℝ)) := sub_pos.mpr he
          rw [show (-89 / 80 : ℝ) * x + (107 / 112 : ℝ) = (271 / 560 : ℝ) * (x - (1 / 2 : ℝ))^1 * ((3 / 4 : ℝ) - x)^0 + ((447 / 280 : ℝ) * (x - (1 / 2 : ℝ))^0 * ((3 / 4 : ℝ) - x)^1) by ring]
          exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
      linarith only [hpos, rangeLow]
    · have hleft : (3 / 4 : ℝ) ≤ x := le_of_lt (lt_of_not_ge hsplit)
      have hpos : 0 < (-55447 / 25600 : ℝ) * x^2 + (11427 / 2560 : ℝ) * x + (-13913 / 7168 : ℝ) := by
        have hL : 0 ≤ (x - (3 / 4 : ℝ)) := sub_nonneg.mpr hleft
        have hR : 0 ≤ ((1 : ℝ) - x) := sub_nonneg.mpr hright
        rcases eq_or_lt_of_le hleft with he | he
        · rw [← he]
          norm_num
        · have hL' : 0 < (x - (3 / 4 : ℝ)) := sub_pos.mpr he
          rw [show (-55447 / 25600 : ℝ) * x^2 + (11427 / 2560 : ℝ) * x + (-13913 / 7168 : ℝ) = (999 / 175 : ℝ) * (x - (3 / 4 : ℝ))^2 * ((1 : ℝ) - x)^0 + ((30491 / 2800 : ℝ) * (x - (3 / 4 : ℝ))^1 * ((1 : ℝ) - x)^1 + (540319 / 179200 : ℝ) * (x - (3 / 4 : ℝ))^0 * ((1 : ℝ) - x)^2) by ring]
          exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
      linarith only [hpos, root]

theorem excludeA2B2Shift130 (x y : ℝ) (hleft : 0 ≤ x) (hright : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hx : (-21 / 16 : ℝ) * y^1 + (21 / 16 : ℝ) = 0)
    (hy : (-7 / 4 : ℝ) * x^1 + (-7 / 8 : ℝ) * y^1 + (5 / 8 : ℝ) = 0) : False := by
  have other : y = (1 : ℝ) := by linear_combination (-16 / 21 : ℝ) * hx
  have resultant : (147 / 64 : ℝ) * x^1 + (21 / 64 : ℝ) = 0 := by
    linear_combination (7 / 8 : ℝ) * hx - (21 / 16 : ℝ) * hy
  rw [other] at hy0 hy1

  have root : (147 / 64 : ℝ) * x + (21 / 64 : ℝ) = 0 := by linear_combination resultant
  have rangeLow := hy0
  have rangeHigh := hy1
  have hpos : 0 < (147 / 64 : ℝ) * x + (21 / 64 : ℝ) := by
    have hL : 0 ≤ (x - (0 : ℝ)) := sub_nonneg.mpr hleft
    have hR : 0 ≤ ((1 : ℝ) - x) := sub_nonneg.mpr hright
    rcases eq_or_lt_of_le hleft with he | he
    · rw [← he]
      norm_num
    · have hL' : 0 < (x - (0 : ℝ)) := sub_pos.mpr he
      rw [show (147 / 64 : ℝ) * x + (21 / 64 : ℝ) = (21 / 8 : ℝ) * (x - (0 : ℝ))^1 * ((1 : ℝ) - x)^0 + ((21 / 64 : ℝ) * (x - (0 : ℝ))^0 * ((1 : ℝ) - x)^1) by ring]
      exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  linarith only [hpos, root]

theorem excludeA3B1Shift130 (x y : ℝ) (hleft : 0 ≤ x) (hright : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hx : (-11 / 10 : ℝ) * x^2 + (8 / 5 : ℝ) * x^1 + (89 / 80 : ℝ) * y^2 + (-17 / 40 : ℝ) * y^1 + (-3 / 16 : ℝ) = 0)
    (hy : (3 / 4 : ℝ) * x^2 + (1 / 2 : ℝ) * x^1 + (-29 / 40 : ℝ) * y^2 + (37 / 20 : ℝ) * y^1 + (-19 / 8 : ℝ) = 0) : False := by
  have other : y = (-59 / 2800 : ℝ) * x^2 + (-1373 / 1400 : ℝ) * x + (127 / 80 : ℝ) := by linear_combination (29 / 70 : ℝ) * hx - (-89 / 140 : ℝ) * hy
  have resultant : (1373 / 800 : ℝ) * x^2 + (-1269 / 400 : ℝ) * x^1 + (-7 / 4 : ℝ) * y^2 + (217 / 160 : ℝ) = 0 := by
    linear_combination (-37 / 20 : ℝ) * hx - (17 / 40 : ℝ) * hy
  rw [other] at hy0 hy1
  try rw [other] at resultant
  have root : (-3481 / 4480000 : ℝ) * x^4 + (-81007 / 1120000 : ℝ) * x^3 + (336397 / 2240000 : ℝ) * x^2 + (72851 / 32000 : ℝ) * x + (-78183 / 25600 : ℝ) = 0 := by linear_combination resultant
  have rangeLow := hy0
  have rangeHigh := hy1
  have hpos : 0 < (3481 / 4480000 : ℝ) * x^4 + (81007 / 1120000 : ℝ) * x^3 + (-336397 / 2240000 : ℝ) * x^2 + (-72851 / 32000 : ℝ) * x + (78183 / 25600 : ℝ) := by
    have hL : 0 ≤ (x - (0 : ℝ)) := sub_nonneg.mpr hleft
    have hR : 0 ≤ ((1 : ℝ) - x) := sub_nonneg.mpr hright
    rcases eq_or_lt_of_le hleft with he | he
    · rw [← he]
      norm_num
    · have hL' : 0 < (x - (0 : ℝ)) := sub_pos.mpr he
      rw [show (3481 / 4480000 : ℝ) * x^4 + (81007 / 1120000 : ℝ) * x^3 + (-336397 / 2240000 : ℝ) * x^2 + (-72851 / 32000 : ℝ) * x + (78183 / 25600 : ℝ) = (1961 / 2800 : ℝ) * (x - (0 : ℝ))^4 * ((1 : ℝ) - x)^0 + ((9027 / 1750 : ℝ) * (x - (0 : ℝ))^3 * ((1 : ℝ) - x)^1 + (3176371 / 280000 : ℝ) * (x - (0 : ℝ))^2 * ((1 : ℝ) - x)^2 + (19879 / 2000 : ℝ) * (x - (0 : ℝ))^1 * ((1 : ℝ) - x)^3 + (78183 / 25600 : ℝ) * (x - (0 : ℝ))^0 * ((1 : ℝ) - x)^4) by ring]
      exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  linarith only [hpos, root]

theorem excludeA3B2Shift130 (x y : ℝ) (hleft : 0 ≤ x) (hright : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hx : (-11 / 10 : ℝ) * x^2 + (8 / 5 : ℝ) * x^1 + (-21 / 16 : ℝ) * y^1 + (21 / 16 : ℝ) = 0)
    (hy : (3 / 4 : ℝ) * x^2 + (1 / 2 : ℝ) * x^1 + (-7 / 8 : ℝ) * y^1 + (5 / 8 : ℝ) = 0) : False := by
  have other : y = (-88 / 105 : ℝ) * x^2 + (128 / 105 : ℝ) * x + (1 : ℝ) := by linear_combination (-16 / 21 : ℝ) * hx
  have resultant : (-623 / 320 : ℝ) * x^2 + (119 / 160 : ℝ) * x^1 + (21 / 64 : ℝ) = 0 := by
    linear_combination (7 / 8 : ℝ) * hx - (21 / 16 : ℝ) * hy
  rw [other] at hy0 hy1

  have root : (-623 / 320 : ℝ) * x^2 + (119 / 160 : ℝ) * x + (21 / 64 : ℝ) = 0 := by linear_combination resultant
  have rangeLow := hy0
  have rangeHigh := hy1
  by_cases hsplit : x ≤ (1 / 2 : ℝ)
  · have hright := hsplit
    have hpos : 0 < (-623 / 320 : ℝ) * x^2 + (119 / 160 : ℝ) * x + (21 / 64 : ℝ) := by
      have hL : 0 ≤ (x - (0 : ℝ)) := sub_nonneg.mpr hleft
      have hR : 0 ≤ ((1 / 2 : ℝ) - x) := sub_nonneg.mpr hright
      rcases eq_or_lt_of_le hleft with he | he
      · rw [← he]
        norm_num
      · have hL' : 0 < (x - (0 : ℝ)) := sub_pos.mpr he
        rw [show (-623 / 320 : ℝ) * x^2 + (119 / 160 : ℝ) * x + (21 / 64 : ℝ) = (273 / 320 : ℝ) * (x - (0 : ℝ))^2 * ((1 / 2 : ℝ) - x)^0 + ((329 / 80 : ℝ) * (x - (0 : ℝ))^1 * ((1 / 2 : ℝ) - x)^1 + (21 / 16 : ℝ) * (x - (0 : ℝ))^0 * ((1 / 2 : ℝ) - x)^2) by ring]
        exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    linarith only [hpos, root]
  · have hleft : (1 / 2 : ℝ) ≤ x := le_of_lt (lt_of_not_ge hsplit)
    have hpos : 0 < (-88 / 105 : ℝ) * x^2 + (128 / 105 : ℝ) * x := by
      have hL : 0 ≤ (x - (1 / 2 : ℝ)) := sub_nonneg.mpr hleft
      have hR : 0 ≤ ((1 : ℝ) - x) := sub_nonneg.mpr hright
      rcases eq_or_lt_of_le hleft with he | he
      · rw [← he]
        norm_num
      · have hL' : 0 < (x - (1 / 2 : ℝ)) := sub_pos.mpr he
        rw [show (-88 / 105 : ℝ) * x^2 + (128 / 105 : ℝ) * x = (32 / 21 : ℝ) * (x - (1 / 2 : ℝ))^2 * ((1 : ℝ) - x)^0 + ((416 / 105 : ℝ) * (x - (1 / 2 : ℝ))^1 * ((1 : ℝ) - x)^1 + (8 / 5 : ℝ) * (x - (1 / 2 : ℝ))^0 * ((1 : ℝ) - x)^2) by ring]
        exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    linarith only [hpos, rangeHigh]

theorem excludeA3B3Shift130 (x y : ℝ) (hleft : 0 ≤ x) (hright : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hx : (-11 / 10 : ℝ) * x^2 + (8 / 5 : ℝ) * x^1 + (1 / 80 : ℝ) * y^2 + (47 / 40 : ℝ) * y^1 + (-3 / 16 : ℝ) = 0)
    (hy : (3 / 4 : ℝ) * x^2 + (1 / 2 : ℝ) * x^1 + (59 / 40 : ℝ) * y^2 + (-27 / 20 : ℝ) * y^1 + (-3 / 8 : ℝ) = 0) : False := by
  have other : y = (373 / 400 : ℝ) * x^2 + (-269 / 200 : ℝ) * x + (87 / 560 : ℝ) := by linear_combination (59 / 70 : ℝ) * hx - (1 / 140 : ℝ) * hy
  have resultant : (-483 / 800 : ℝ) * x^2 + (1099 / 400 : ℝ) * x^1 + (7 / 4 : ℝ) * y^2 + (-111 / 160 : ℝ) = 0 := by
    linear_combination (27 / 20 : ℝ) * hx - (-47 / 40 : ℝ) * hy
  rw [other] at hy0 hy1
  try rw [other] at resultant
  have root : (973903 / 640000 : ℝ) * x^4 + (-702359 / 160000 : ℝ) * x^3 + (982109 / 320000 : ℝ) * x^2 + (64517 / 32000 : ℝ) * x + (-116751 / 179200 : ℝ) = 0 := by linear_combination resultant
  have rangeLow := hy0
  have rangeHigh := hy1
  by_cases hsplit : x ≤ (1 / 2 : ℝ)
  · have hright := hsplit
    by_cases hsplit : x ≤ (1 / 4 : ℝ)
    · have hright := hsplit
      have hpos : 0 < (-973903 / 640000 : ℝ) * x^4 + (702359 / 160000 : ℝ) * x^3 + (-982109 / 320000 : ℝ) * x^2 + (-64517 / 32000 : ℝ) * x + (116751 / 179200 : ℝ) := by
        have hL : 0 ≤ (x - (0 : ℝ)) := sub_nonneg.mpr hleft
        have hR : 0 ≤ ((1 / 4 : ℝ) - x) := sub_nonneg.mpr hright
        rcases eq_or_lt_of_le hleft with he | he
        · rw [← he]
          norm_num
        · have hL' : 0 < (x - (0 : ℝ)) := sub_pos.mpr he
          rw [show (-973903 / 640000 : ℝ) * x^4 + (702359 / 160000 : ℝ) * x^3 + (-982109 / 320000 : ℝ) * x^2 + (-64517 / 32000 : ℝ) * x + (116751 / 179200 : ℝ) = (20988551 / 4480000 : ℝ) * (x - (0 : ℝ))^4 * ((1 / 4 : ℝ) - x)^0 + ((55830501 / 280000 : ℝ) * (x - (0 : ℝ))^3 * ((1 / 4 : ℝ) - x)^1 + (79032157 / 140000 : ℝ) * (x - (0 : ℝ))^2 * ((1 / 4 : ℝ) - x)^2 + (1883401 / 3500 : ℝ) * (x - (0 : ℝ))^1 * ((1 / 4 : ℝ) - x)^3 + (116751 / 700 : ℝ) * (x - (0 : ℝ))^0 * ((1 / 4 : ℝ) - x)^4) by ring]
          exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
      linarith only [hpos, root]
    · have hleft : (1 / 4 : ℝ) ≤ x := le_of_lt (lt_of_not_ge hsplit)
      have hpos : 0 < (-373 / 400 : ℝ) * x^2 + (269 / 200 : ℝ) * x + (-87 / 560 : ℝ) := by
        have hL : 0 ≤ (x - (1 / 4 : ℝ)) := sub_nonneg.mpr hleft
        have hR : 0 ≤ ((1 / 2 : ℝ) - x) := sub_nonneg.mpr hright
        rcases eq_or_lt_of_le hleft with he | he
        · rw [← he]
          norm_num
        · have hL' : 0 < (x - (1 / 4 : ℝ)) := sub_pos.mpr he
          rw [show (-373 / 400 : ℝ) * x^2 + (269 / 200 : ℝ) * x + (-87 / 560 : ℝ) = (3181 / 700 : ℝ) * (x - (1 / 4 : ℝ))^2 * ((1 / 2 : ℝ) - x)^0 + ((5207 / 700 : ℝ) * (x - (1 / 4 : ℝ))^1 * ((1 / 2 : ℝ) - x)^1 + (5493 / 2800 : ℝ) * (x - (1 / 4 : ℝ))^0 * ((1 / 2 : ℝ) - x)^2) by ring]
          exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
      linarith only [hpos, rangeLow]
  · have hleft : (1 / 2 : ℝ) ≤ x := le_of_lt (lt_of_not_ge hsplit)
    have hpos : 0 < (973903 / 640000 : ℝ) * x^4 + (-702359 / 160000 : ℝ) * x^3 + (982109 / 320000 : ℝ) * x^2 + (64517 / 32000 : ℝ) * x + (-116751 / 179200 : ℝ) := by
      have hL : 0 ≤ (x - (1 / 2 : ℝ)) := sub_nonneg.mpr hleft
      have hR : 0 ≤ ((1 : ℝ) - x) := sub_nonneg.mpr hright
      rcases eq_or_lt_of_le hleft with he | he
      · rw [← he]
        norm_num
      · have hL' : 0 < (x - (1 / 2 : ℝ)) := sub_pos.mpr he
        rw [show (973903 / 640000 : ℝ) * x^4 + (-702359 / 160000 : ℝ) * x^3 + (982109 / 320000 : ℝ) * x^2 + (64517 / 32000 : ℝ) * x + (-116751 / 179200 : ℝ) = (4384 / 175 : ℝ) * (x - (1 / 2 : ℝ))^4 * ((1 : ℝ) - x)^0 + ((80176 / 875 : ℝ) * (x - (1 / 2 : ℝ))^3 * ((1 : ℝ) - x)^1 + (1056137 / 8750 : ℝ) * (x - (1 / 2 : ℝ))^2 * ((1 : ℝ) - x)^2 + (4432751 / 70000 : ℝ) * (x - (1 / 2 : ℝ))^1 * ((1 : ℝ) - x)^3 + (48041961 / 4480000 : ℝ) * (x - (1 / 2 : ℝ))^0 * ((1 : ℝ) - x)^4) by ring]
        exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    linarith only [hpos, root]

theorem excludeA3B3Shift230 (x y : ℝ) (hleft : 0 ≤ x) (hright : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hx : (-11 / 10 : ℝ) * x^2 + (8 / 5 : ℝ) * x^1 + (1 / 80 : ℝ) * y^2 + (47 / 40 : ℝ) * y^1 + (-27 / 16 : ℝ) = 0)
    (hy : (3 / 4 : ℝ) * x^2 + (1 / 2 : ℝ) * x^1 + (59 / 40 : ℝ) * y^2 + (-27 / 20 : ℝ) * y^1 + (5 / 8 : ℝ) = 0) : False := by
  have other : y = (373 / 400 : ℝ) * x^2 + (-269 / 200 : ℝ) * x + (799 / 560 : ℝ) := by linear_combination (59 / 70 : ℝ) * hx - (1 / 140 : ℝ) * hy
  have resultant : (-483 / 800 : ℝ) * x^2 + (1099 / 400 : ℝ) * x^1 + (7 / 4 : ℝ) * y^2 + (-247 / 160 : ℝ) = 0 := by
    linear_combination (27 / 20 : ℝ) * hx - (-47 / 40 : ℝ) * hy
  rw [other] at hy0 hy1
  try rw [other] at resultant
  have root : (973903 / 640000 : ℝ) * x^4 + (-702359 / 160000 : ℝ) * x^3 + (2309989 / 320000 : ℝ) * x^2 + (-127011 / 32000 : ℝ) * x + (361761 / 179200 : ℝ) = 0 := by linear_combination resultant
  have rangeLow := hy0
  have rangeHigh := hy1
  have hpos : 0 < (973903 / 640000 : ℝ) * x^4 + (-702359 / 160000 : ℝ) * x^3 + (2309989 / 320000 : ℝ) * x^2 + (-127011 / 32000 : ℝ) * x + (361761 / 179200 : ℝ) := by
    have hL : 0 ≤ (x - (0 : ℝ)) := sub_nonneg.mpr hleft
    have hR : 0 ≤ ((1 : ℝ) - x) := sub_nonneg.mpr hright
    rcases eq_or_lt_of_le hleft with he | he
    · rw [← he]
      norm_num
    · have hL' : 0 < (x - (0 : ℝ)) := sub_pos.mpr he
      rw [show (973903 / 640000 : ℝ) * x^4 + (-702359 / 160000 : ℝ) * x^3 + (2309989 / 320000 : ℝ) * x^2 + (-127011 / 32000 : ℝ) * x + (361761 / 179200 : ℝ) = (6721 / 2800 : ℝ) * (x - (0 : ℝ))^4 * ((1 : ℝ) - x)^0 + ((10877 / 1750 : ℝ) * (x - (0 : ℝ))^3 * ((1 : ℝ) - x)^1 + (2078711 / 280000 : ℝ) * (x - (0 : ℝ))^2 * ((1 : ℝ) - x)^2 + (57483 / 14000 : ℝ) * (x - (0 : ℝ))^1 * ((1 : ℝ) - x)^3 + (361761 / 179200 : ℝ) * (x - (0 : ℝ))^0 * ((1 : ℝ) - x)^4) by ring]
      exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  linarith only [hpos, root]

theorem crossingA1A2Equations30 :
    ∃! w : ℝ × ℝ, w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.2 ∈ Set.Icc (0:ℝ) 1 ∧
      ((11 / 10 : ℝ) * w.1^2 + (-8 / 5 : ℝ) * w.1^1 = 0) ∧
      ((3 / 4 : ℝ) * w.1^2 + (1 / 2 : ℝ) * w.1^1 + (7 / 4 : ℝ) * w.2^1 = 0) := by
  let u : ℝ := (0 : ℝ)
  have hu0 : 0 ≤ u := by norm_num [u]
  have hu1 : u ≤ 1 := by norm_num [u]
  have huRoot : (1 : ℝ) * u = 0 := by norm_num [u]
  have hv0 : 0 ≤ (-3 / 7 : ℝ) * u^2 + (-2 / 7 : ℝ) * u := by norm_num [u]
  have hv1 : (-3 / 7 : ℝ) * u^2 + (-2 / 7 : ℝ) * u ≤ 1 := by norm_num [u]
  refine ⟨(u,(-3 / 7 : ℝ) * u^2 + (-2 / 7 : ℝ) * u),⟨⟨hu0,hu1⟩,⟨hv0,hv1⟩,?_,?_⟩,?_⟩
  · dsimp only; linear_combination ((11 / 10 : ℝ) * u + (-8 / 5 : ℝ)) * huRoot
  · dsimp only; linear_combination ((0 : ℝ)) * huRoot
  · rintro ⟨x,y⟩ ⟨hxBox,hyBox,hx,hy⟩
    dsimp only at hx hy
    have hleft : 0 ≤ x := hxBox.1
    have hright : x ≤ 1 := hxBox.2
    have other : y = (-3 / 7 : ℝ) * x^2 + (-2 / 7 : ℝ) * x := by linear_combination (4 / 7 : ℝ) * hy
    have resultant : (-77 / 40 : ℝ) * x^2 + (14 / 5 : ℝ) * x^1 = 0 := by
      linear_combination (-7 / 4 : ℝ) * hx - (0 : ℝ) * hy

    have productZero : ((1 : ℝ) * x) * ((-77 / 40 : ℝ) * x + (14 / 5 : ℝ)) = 0 := by
      linear_combination resultant
    have restNonzero : (-77 / 40 : ℝ) * x + (14 / 5 : ℝ) ≠ 0 := by
      intro hzero
      have hpos : 0 < (-77 / 40 : ℝ) * x + (14 / 5 : ℝ) := by
        have hpos : 0 < (-77 / 40 : ℝ) * x + (14 / 5 : ℝ) := by
          have hL : 0 ≤ (x - (0 : ℝ)) := sub_nonneg.mpr hleft
          have hR : 0 ≤ ((1 : ℝ) - x) := sub_nonneg.mpr hright
          rcases eq_or_lt_of_le hleft with he | he
          · rw [← he]
            norm_num
          · have hL' : 0 < (x - (0 : ℝ)) := sub_pos.mpr he
            rw [show (-77 / 40 : ℝ) * x + (14 / 5 : ℝ) = (7 / 8 : ℝ) * (x - (0 : ℝ))^1 * ((1 : ℝ) - x)^0 + ((14 / 5 : ℝ) * (x - (0 : ℝ))^0 * ((1 : ℝ) - x)^1) by ring]
            exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
        exact hpos
      linarith only [hpos, hzero]
    have xroot := (mul_eq_zero.mp productZero).resolve_right restNonzero
    have eq : x=u := by linarith only [xroot,huRoot]
    apply Prod.ext eq
    dsimp only
    rw [other] ; try rw [eq]

theorem crossingA1A3Equations30 :
    ∃! w : ℝ × ℝ, w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.2 ∈ Set.Icc (0:ℝ) 1 ∧
      ((11 / 10 : ℝ) * w.1^2 + (-8 / 5 : ℝ) * w.1^1 + (11 / 10 : ℝ) * w.2^2 + (-8 / 5 : ℝ) * w.2^1 = 0) ∧
      ((3 / 4 : ℝ) * w.1^2 + (1 / 2 : ℝ) * w.1^1 + (-3 / 4 : ℝ) * w.2^2 + (-1 / 2 : ℝ) * w.2^1 = 0) := by
  let u : ℝ := (0 : ℝ)
  have hu0 : 0 ≤ u := by norm_num [u]
  have hu1 : u ≤ 1 := by norm_num [u]
  have huRoot : (1 : ℝ) * u = 0 := by norm_num [u]
  have hv0 : 0 ≤ (33 / 35 : ℝ) * u^2 + (-13 / 35 : ℝ) * u := by norm_num [u]
  have hv1 : (33 / 35 : ℝ) * u^2 + (-13 / 35 : ℝ) * u ≤ 1 := by norm_num [u]
  refine ⟨(u,(33 / 35 : ℝ) * u^2 + (-13 / 35 : ℝ) * u),⟨⟨hu0,hu1⟩,⟨hv0,hv1⟩,?_,?_⟩,?_⟩
  · dsimp only; linear_combination ((11979 / 12250 : ℝ) * u^3 + (-4719 / 6125 : ℝ) * u^2 + (-1573 / 6125 : ℝ) * u + (-176 / 175 : ℝ)) * huRoot
  · dsimp only; linear_combination ((-3267 / 4900 : ℝ) * u^3 + (1287 / 2450 : ℝ) * u^2 + (429 / 2450 : ℝ) * u + (24 / 35 : ℝ)) * huRoot
  · rintro ⟨x,y⟩ ⟨hxBox,hyBox,hx,hy⟩
    dsimp only at hx hy
    have hleft : 0 ≤ x := hxBox.1
    have hright : x ≤ 1 := hxBox.2
    have other : y = (33 / 35 : ℝ) * x^2 + (-13 / 35 : ℝ) * x := by linear_combination (-3 / 7 : ℝ) * hx - (22 / 35 : ℝ) * hy
    have resultant : (-13 / 20 : ℝ) * x^2 + (-8 / 5 : ℝ) * x^1 + (7 / 4 : ℝ) * y^2 = 0 := by
      linear_combination (1 / 2 : ℝ) * hx - (8 / 5 : ℝ) * hy
    try rw [other] at resultant
    have productZero : ((1 : ℝ) * x) * ((1089 / 700 : ℝ) * x^3 + (-429 / 350 : ℝ) * x^2 + (-143 / 350 : ℝ) * x + (-8 / 5 : ℝ)) = 0 := by
      linear_combination resultant
    have restNonzero : (1089 / 700 : ℝ) * x^3 + (-429 / 350 : ℝ) * x^2 + (-143 / 350 : ℝ) * x + (-8 / 5 : ℝ) ≠ 0 := by
      intro hzero
      have hpos : 0 < (-1089 / 700 : ℝ) * x^3 + (429 / 350 : ℝ) * x^2 + (143 / 350 : ℝ) * x + (8 / 5 : ℝ) := by
        have hpos : 0 < (-1089 / 700 : ℝ) * x^3 + (429 / 350 : ℝ) * x^2 + (143 / 350 : ℝ) * x + (8 / 5 : ℝ) := by
          have hL : 0 ≤ (x - (0 : ℝ)) := sub_nonneg.mpr hleft
          have hR : 0 ≤ ((1 : ℝ) - x) := sub_nonneg.mpr hright
          rcases eq_or_lt_of_le hleft with he | he
          · rw [← he]
            norm_num
          · have hL' : 0 < (x - (0 : ℝ)) := sub_pos.mpr he
            rw [show (-1089 / 700 : ℝ) * x^3 + (429 / 350 : ℝ) * x^2 + (143 / 350 : ℝ) * x + (8 / 5 : ℝ) = (47 / 28 : ℝ) * (x - (0 : ℝ))^3 * ((1 : ℝ) - x)^0 + ((479 / 70 : ℝ) * (x - (0 : ℝ))^2 * ((1 : ℝ) - x)^1 + (1823 / 350 : ℝ) * (x - (0 : ℝ))^1 * ((1 : ℝ) - x)^2 + (8 / 5 : ℝ) * (x - (0 : ℝ))^0 * ((1 : ℝ) - x)^3) by ring]
            exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
        exact hpos
      linarith only [hpos, hzero]
    have xroot := (mul_eq_zero.mp productZero).resolve_right restNonzero
    have eq : x=u := by linarith only [xroot,huRoot]
    apply Prod.ext eq
    dsimp only
    rw [other] ; try rw [eq]

theorem crossingA1B1Equations30 :
    ∃! w : ℝ × ℝ, w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.2 ∈ Set.Icc (0:ℝ) 1 ∧
      ((11 / 10 : ℝ) * w.1^2 + (-8 / 5 : ℝ) * w.1^1 + (89 / 80 : ℝ) * w.2^2 + (-17 / 40 : ℝ) * w.2^1 + (-3 / 16 : ℝ) = 0) ∧
      ((3 / 4 : ℝ) * w.1^2 + (1 / 2 : ℝ) * w.1^1 + (-29 / 40 : ℝ) * w.2^2 + (37 / 20 : ℝ) * w.2^1 + (-19 / 8 : ℝ) = 0) := by
  let u : ℝ := (1 : ℝ)
  have hu0 : 0 ≤ u := by norm_num [u]
  have hu1 : u ≤ 1 := by norm_num [u]
  have huRoot : (1 : ℝ) * u + (-1 : ℝ) = 0 := by norm_num [u]
  have hv0 : 0 ≤ (-373 / 400 : ℝ) * u^2 + (69 / 200 : ℝ) * u + (127 / 80 : ℝ) := by norm_num [u]
  have hv1 : (-373 / 400 : ℝ) * u^2 + (69 / 200 : ℝ) * u + (127 / 80 : ℝ) ≤ 1 := by norm_num [u]
  refine ⟨(u,(-373 / 400 : ℝ) * u^2 + (69 / 200 : ℝ) * u + (127 / 80 : ℝ)),⟨⟨hu0,hu1⟩,⟨hv0,hv1⟩,?_,?_⟩,?_⟩
  · dsimp only; linear_combination ((12382481 / 12800000 : ℝ) * u^3 + (3220109 / 12800000 : ℝ) * u^2 + (-3618473 / 2560000 : ℝ) * u + (-994041 / 512000 : ℝ)) * huRoot
  · dsimp only; linear_combination ((-4034741 / 6400000 : ℝ) * u^3 + (-1049249 / 6400000 : ℝ) * u^2 + (1179053 / 1280000 : ℝ) * u + (323901 / 256000 : ℝ)) * huRoot
  · rintro ⟨x,y⟩ ⟨hxBox,hyBox,hx,hy⟩
    dsimp only at hx hy
    have hleft : 0 ≤ x := hxBox.1
    have hright : x ≤ 1 := hxBox.2
    have other : y = (-373 / 400 : ℝ) * x^2 + (69 / 200 : ℝ) * x + (127 / 80 : ℝ) := by linear_combination (29 / 70 : ℝ) * hx - (-89 / 140 : ℝ) * hy
    have resultant : (-1883 / 800 : ℝ) * x^2 + (1099 / 400 : ℝ) * x^1 + (-7 / 4 : ℝ) * y^2 + (217 / 160 : ℝ) = 0 := by
      linear_combination (-37 / 20 : ℝ) * hx - (17 / 40 : ℝ) * hy
    try rw [other] at resultant
    have productZero : ((1 : ℝ) * x + (-1 : ℝ)) * ((-973903 / 640000 : ℝ) * x^3 + (-253267 / 640000 : ℝ) * x^2 + (284599 / 128000 : ℝ) * x + (78183 / 25600 : ℝ)) = 0 := by
      linear_combination resultant
    have restNonzero : (-973903 / 640000 : ℝ) * x^3 + (-253267 / 640000 : ℝ) * x^2 + (284599 / 128000 : ℝ) * x + (78183 / 25600 : ℝ) ≠ 0 := by
      intro hzero
      have hpos : 0 < (-973903 / 640000 : ℝ) * x^3 + (-253267 / 640000 : ℝ) * x^2 + (284599 / 128000 : ℝ) * x + (78183 / 25600 : ℝ) := by
        have hpos : 0 < (-973903 / 640000 : ℝ) * x^3 + (-253267 / 640000 : ℝ) * x^2 + (284599 / 128000 : ℝ) * x + (78183 / 25600 : ℝ) := by
          have hL : 0 ≤ (x - (0 : ℝ)) := sub_nonneg.mpr hleft
          have hR : 0 ≤ ((1 : ℝ) - x) := sub_nonneg.mpr hright
          rcases eq_or_lt_of_le hleft with he | he
          · rw [← he]
            norm_num
          · have hL' : 0 < (x - (0 : ℝ)) := sub_pos.mpr he
            rw [show (-973903 / 640000 : ℝ) * x^3 + (-253267 / 640000 : ℝ) * x^2 + (284599 / 128000 : ℝ) * x + (78183 / 25600 : ℝ) = (84 / 25 : ℝ) * (x - (0 : ℝ))^3 * ((1 : ℝ) - x)^0 + ((33033 / 2500 : ℝ) * (x - (0 : ℝ))^2 * ((1 : ℝ) - x)^1 + (22771 / 2000 : ℝ) * (x - (0 : ℝ))^1 * ((1 : ℝ) - x)^2 + (78183 / 25600 : ℝ) * (x - (0 : ℝ))^0 * ((1 : ℝ) - x)^3) by ring]
            exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
        exact hpos
      linarith only [hpos, hzero]
    have xroot := (mul_eq_zero.mp productZero).resolve_right restNonzero
    have eq : x=u := by linarith only [xroot,huRoot]
    apply Prod.ext eq
    dsimp only
    rw [other] ; try rw [eq]

theorem crossingA1B2Equations30 :
    ∃! w : ℝ × ℝ, w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.2 ∈ Set.Icc (0:ℝ) 1 ∧
      ((11 / 10 : ℝ) * w.1^2 + (-8 / 5 : ℝ) * w.1^1 + (-21 / 16 : ℝ) * w.2^1 + (21 / 16 : ℝ) = 0) ∧
      ((3 / 4 : ℝ) * w.1^2 + (1 / 2 : ℝ) * w.1^1 + (-7 / 8 : ℝ) * w.2^1 + (5 / 8 : ℝ) = 0) := by
  let u : ℝ := (-47 : ℝ) + (1 / 2 : ℝ) * Real.sqrt (8896 : ℝ)
  have rLo : (9431 / 100 : ℝ) ≤ Real.sqrt (8896 : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have rHi : Real.sqrt (8896 : ℝ) ≤ (2358 / 25 : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  have hleft : (3 / 20 : ℝ) ≤ u := by dsimp [u]; linarith only [rLo, rHi]
  have hright : u ≤ (4 / 25 : ℝ) := by dsimp [u]; linarith only [rLo, rHi]
  have hu0 : 0 ≤ u := by linarith only [hleft]
  have hu1 : u ≤ 1 := by linarith only [hright]
  have root := Real.sq_sqrt (show 0 ≤ (8896 : ℝ) by norm_num)
  have huRoot : (1 : ℝ) * u^2 + (94 : ℝ) * u + (-15 : ℝ) = 0 := by dsimp [u]; nlinarith only [root]
  have hv0 : 0 ≤ (88 / 105 : ℝ) * u^2 + (-128 / 105 : ℝ) * u + (1 : ℝ) := by
    apply le_of_lt
    have hpos : 0 < (88 / 105 : ℝ) * u^2 + (-128 / 105 : ℝ) * u + (1 : ℝ) := by
      have hL : 0 ≤ (u - (3 / 20 : ℝ)) := sub_nonneg.mpr hleft
      have hR : 0 ≤ ((4 / 25 : ℝ) - u) := sub_nonneg.mpr hright
      rcases eq_or_lt_of_le hleft with he | he
      · rw [← he]
        norm_num
      · have hL' : 0 < (u - (3 / 20 : ℝ)) := sub_pos.mpr he
        rw [show (88 / 105 : ℝ) * u^2 + (-128 / 105 : ℝ) * u + (1 : ℝ) = (867728 / 105 : ℝ) * (u - (3 / 20 : ℝ))^2 * ((4 / 25 : ℝ) - u)^0 + ((349088 / 21 : ℝ) * (u - (3 / 20 : ℝ))^1 * ((4 / 25 : ℝ) - u)^1 + (8360 : ℝ) * (u - (3 / 20 : ℝ))^0 * ((4 / 25 : ℝ) - u)^2) by ring]
        exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    exact hpos
  have hv1 : (88 / 105 : ℝ) * u^2 + (-128 / 105 : ℝ) * u + (1 : ℝ) ≤ 1 := by
    have p : 0 < (-88 / 105 : ℝ) * u^2 + (128 / 105 : ℝ) * u := by
      have hpos : 0 < (-88 / 105 : ℝ) * u^2 + (128 / 105 : ℝ) * u := by
        have hL : 0 ≤ (u - (3 / 20 : ℝ)) := sub_nonneg.mpr hleft
        have hR : 0 ≤ ((4 / 25 : ℝ) - u) := sub_nonneg.mpr hright
        rcases eq_or_lt_of_le hleft with he | he
        · rw [← he]
          norm_num
        · have hL' : 0 < (u - (3 / 20 : ℝ)) := sub_pos.mpr he
          rw [show (-88 / 105 : ℝ) * u^2 + (128 / 105 : ℝ) * u = (182272 / 105 : ℝ) * (u - (3 / 20 : ℝ))^2 * ((4 / 25 : ℝ) - u)^0 + ((70912 / 21 : ℝ) * (u - (3 / 20 : ℝ))^1 * ((4 / 25 : ℝ) - u)^1 + (1640 : ℝ) * (u - (3 / 20 : ℝ))^0 * ((4 / 25 : ℝ) - u)^2) by ring]
          exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
      exact hpos
    linarith only [p]
  refine ⟨(u,(88 / 105 : ℝ) * u^2 + (-128 / 105 : ℝ) * u + (1 : ℝ)),⟨⟨hu0,hu1⟩,⟨hv0,hv1⟩,?_,?_⟩,?_⟩
  · dsimp only; linear_combination ((0 : ℝ)) * huRoot
  · dsimp only; linear_combination ((1 / 60 : ℝ)) * huRoot
  · rintro ⟨x,y⟩ ⟨hxBox,hyBox,hx,hy⟩
    dsimp only at hx hy
    have hleft : 0 ≤ x := hxBox.1
    have hright : x ≤ 1 := hxBox.2
    have other : y = (88 / 105 : ℝ) * x^2 + (-128 / 105 : ℝ) * x + (1 : ℝ) := by linear_combination (-16 / 21 : ℝ) * hx
    have resultant : (-7 / 320 : ℝ) * x^2 + (-329 / 160 : ℝ) * x^1 + (21 / 64 : ℝ) = 0 := by
      linear_combination (7 / 8 : ℝ) * hx - (21 / 16 : ℝ) * hy

    have productZero : ((1 : ℝ) * x^2 + (94 : ℝ) * x + (-15 : ℝ)) * ((-7 / 320 : ℝ)) = 0 := by
      linear_combination resultant
    have restNonzero : (-7 / 320 : ℝ) ≠ 0 := by
      intro hzero
      have hpos : 0 < (7 / 320 : ℝ) := by
        have hpos : 0 < (7 / 320 : ℝ) := by
          norm_num
        exact hpos
      linarith only [hpos, hzero]
    have xroot := (mul_eq_zero.mp productZero).resolve_right restNonzero
    have difference : (x-u)*((1 : ℝ)*(x+u)+(94 : ℝ))=0 := by
      linear_combination xroot-huRoot
    have otherNonzero : (1 : ℝ)*(x+u)+(94 : ℝ) ≠ 0 := by
      intro zero
      have exclusion : (-15 : ℝ) - (1 : ℝ)*x*u=0 := by
        linear_combination xroot-x*zero
      nlinarith only [exclusion,mul_nonneg hleft hu0]
    have eq : x=u := sub_eq_zero.mp ((mul_eq_zero.mp difference).resolve_right otherNonzero)
    apply Prod.ext eq
    dsimp only
    rw [other] ; try rw [eq]

theorem crossingA1B3Equations30 :
    ∃! w : ℝ × ℝ, w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.2 ∈ Set.Icc (0:ℝ) 1 ∧
      ((11 / 10 : ℝ) * w.1^2 + (-8 / 5 : ℝ) * w.1^1 + (1 / 80 : ℝ) * w.2^2 + (47 / 40 : ℝ) * w.2^1 + (-3 / 16 : ℝ) = 0) ∧
      ((3 / 4 : ℝ) * w.1^2 + (1 / 2 : ℝ) * w.1^1 + (59 / 40 : ℝ) * w.2^2 + (-27 / 20 : ℝ) * w.2^1 + (-3 / 8 : ℝ) = 0) := by
  let u : ℝ := (17 / 89 : ℝ) + (1 / 178 : ℝ) * Real.sqrt (6496 : ℝ)
  have rLo : (8059 / 100 : ℝ) ≤ Real.sqrt (6496 : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have rHi : Real.sqrt (6496 : ℝ) ≤ (403 / 5 : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  have hleft : (16 / 25 : ℝ) ≤ u := by dsimp [u]; linarith only [rLo, rHi]
  have hright : u ≤ (13 / 20 : ℝ) := by dsimp [u]; linarith only [rLo, rHi]
  have hu0 : 0 ≤ u := by linarith only [hleft]
  have hu1 : u ≤ 1 := by linarith only [hright]
  have root := Real.sq_sqrt (show 0 ≤ (6496 : ℝ) by norm_num)
  have huRoot : (89 : ℝ) * u^2 + (-34 : ℝ) * u + (-15 : ℝ) = 0 := by dsimp [u]; nlinarith only [root]
  have hv0 : 0 ≤ (-2581 / 2800 : ℝ) * u^2 + (1893 / 1400 : ℝ) * u + (87 / 560 : ℝ) := by
    apply le_of_lt
    have hpos : 0 < (-2581 / 2800 : ℝ) * u^2 + (1893 / 1400 : ℝ) * u + (87 / 560 : ℝ) := by
      have hL : 0 ≤ (u - (16 / 25 : ℝ)) := sub_nonneg.mpr hleft
      have hR : 0 ≤ ((13 / 20 : ℝ) - u) := sub_nonneg.mpr hright
      rcases eq_or_lt_of_le hleft with he | he
      · rw [← he]
        norm_num
      · have hL' : 0 < (u - (16 / 25 : ℝ)) := sub_pos.mpr he
        rw [show (-2581 / 2800 : ℝ) * u^2 + (1893 / 1400 : ℝ) * u + (87 / 560 : ℝ) = (722171 / 112 : ℝ) * (u - (16 / 25 : ℝ))^2 * ((13 / 20 : ℝ) - u)^0 + ((901637 / 70 : ℝ) * (u - (16 / 25 : ℝ))^1 * ((13 / 20 : ℝ) - u)^1 + (1125539 / 175 : ℝ) * (u - (16 / 25 : ℝ))^0 * ((13 / 20 : ℝ) - u)^2) by ring]
        exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    exact hpos
  have hv1 : (-2581 / 2800 : ℝ) * u^2 + (1893 / 1400 : ℝ) * u + (87 / 560 : ℝ) ≤ 1 := by
    have p : 0 < (2581 / 2800 : ℝ) * u^2 + (-1893 / 1400 : ℝ) * u + (473 / 560 : ℝ) := by
      have hpos : 0 < (2581 / 2800 : ℝ) * u^2 + (-1893 / 1400 : ℝ) * u + (473 / 560 : ℝ) := by
        have hL : 0 ≤ (u - (16 / 25 : ℝ)) := sub_nonneg.mpr hleft
        have hR : 0 ≤ ((13 / 20 : ℝ) - u) := sub_nonneg.mpr hright
        rcases eq_or_lt_of_le hleft with he | he
        · rw [← he]
          norm_num
        · have hL' : 0 < (u - (16 / 25 : ℝ)) := sub_pos.mpr he
          rw [show (2581 / 2800 : ℝ) * u^2 + (-1893 / 1400 : ℝ) * u + (473 / 560 : ℝ) = (397829 / 112 : ℝ) * (u - (16 / 25 : ℝ))^2 * ((13 / 20 : ℝ) - u)^0 + ((498363 / 70 : ℝ) * (u - (16 / 25 : ℝ))^1 * ((13 / 20 : ℝ) - u)^1 + (624461 / 175 : ℝ) * (u - (16 / 25 : ℝ))^0 * ((13 / 20 : ℝ) - u)^2) by ring]
          exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
      exact hpos
    linarith only [p]
  refine ⟨(u,(-2581 / 2800 : ℝ) * u^2 + (1893 / 1400 : ℝ) * u + (87 / 560 : ℝ)),⟨⟨hu0,hu1⟩,⟨hv0,hv1⟩,?_,?_⟩,?_⟩
  · dsimp only; linear_combination ((74849 / 627200000 : ℝ) * u^2 + (-95497 / 313600000 : ℝ) * u + (38917 / 125440000 : ℝ)) * huRoot
  · dsimp only; linear_combination ((4416091 / 313600000 : ℝ) * u^2 + (-5634323 / 156800000 : ℝ) * u + (2296103 / 62720000 : ℝ)) * huRoot
  · rintro ⟨x,y⟩ ⟨hxBox,hyBox,hx,hy⟩
    dsimp only at hx hy
    have hleft : 0 ≤ x := hxBox.1
    have hright : x ≤ 1 := hxBox.2
    have other : y = (-2581 / 2800 : ℝ) * x^2 + (1893 / 1400 : ℝ) * x + (87 / 560 : ℝ) := by linear_combination (59 / 70 : ℝ) * hx - (1 / 140 : ℝ) * hy
    have resultant : (1893 / 800 : ℝ) * x^2 + (-629 / 400 : ℝ) * x^1 + (7 / 4 : ℝ) * y^2 + (-111 / 160 : ℝ) = 0 := by
      linear_combination (27 / 20 : ℝ) * hx - (-47 / 40 : ℝ) * hy
    try rw [other] at resultant
    have productZero : ((89 : ℝ) * x^2 + (-34 : ℝ) * x + (-15 : ℝ)) * ((74849 / 4480000 : ℝ) * x^2 + (-95497 / 2240000 : ℝ) * x + (38917 / 896000 : ℝ)) = 0 := by
      linear_combination resultant
    have restNonzero : (74849 / 4480000 : ℝ) * x^2 + (-95497 / 2240000 : ℝ) * x + (38917 / 896000 : ℝ) ≠ 0 := by
      intro hzero
      have hpos : 0 < (74849 / 4480000 : ℝ) * x^2 + (-95497 / 2240000 : ℝ) * x + (38917 / 896000 : ℝ) := by
        have hpos : 0 < (74849 / 4480000 : ℝ) * x^2 + (-95497 / 2240000 : ℝ) * x + (38917 / 896000 : ℝ) := by
          have hL : 0 ≤ (x - (0 : ℝ)) := sub_nonneg.mpr hleft
          have hR : 0 ≤ ((1 : ℝ) - x) := sub_nonneg.mpr hright
          rcases eq_or_lt_of_le hleft with he | he
          · rw [← he]
            norm_num
          · have hL' : 0 < (x - (0 : ℝ)) := sub_pos.mpr he
            rw [show (74849 / 4480000 : ℝ) * x^2 + (-95497 / 2240000 : ℝ) * x + (38917 / 896000 : ℝ) = (1961 / 112000 : ℝ) * (x - (0 : ℝ))^2 * ((1 : ℝ) - x)^0 + ((6193 / 140000 : ℝ) * (x - (0 : ℝ))^1 * ((1 : ℝ) - x)^1 + (38917 / 896000 : ℝ) * (x - (0 : ℝ))^0 * ((1 : ℝ) - x)^2) by ring]
            exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
        exact hpos
      linarith only [hpos, hzero]
    have xroot := (mul_eq_zero.mp productZero).resolve_right restNonzero
    have difference : (x-u)*((89 : ℝ)*(x+u)+(-34 : ℝ))=0 := by
      linear_combination xroot-huRoot
    have otherNonzero : (89 : ℝ)*(x+u)+(-34 : ℝ) ≠ 0 := by
      intro zero
      have exclusion : (-15 : ℝ) - (89 : ℝ)*x*u=0 := by
        linear_combination xroot-x*zero
      nlinarith only [exclusion,mul_nonneg hleft hu0]
    have eq : x=u := sub_eq_zero.mp ((mul_eq_zero.mp difference).resolve_right otherNonzero)
    apply Prod.ext eq
    dsimp only
    rw [other] ; try rw [eq]

theorem crossingA2A3Equations30 :
    ∃! w : ℝ × ℝ, w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.2 ∈ Set.Icc (0:ℝ) 1 ∧
      ((11 / 10 : ℝ) * w.2^2 + (-8 / 5 : ℝ) * w.2^1 = 0) ∧
      ((-7 / 4 : ℝ) * w.1^1 + (-3 / 4 : ℝ) * w.2^2 + (-1 / 2 : ℝ) * w.2^1 = 0) := by
  let u : ℝ := (0 : ℝ)
  have hu0 : 0 ≤ u := by norm_num [u]
  have hu1 : u ≤ 1 := by norm_num [u]
  have huRoot : (1 : ℝ) * u = 0 := by norm_num [u]
  have hv0 : 0 ≤ (-11 / 10 : ℝ) * u := by norm_num [u]
  have hv1 : (-11 / 10 : ℝ) * u ≤ 1 := by norm_num [u]
  refine ⟨(u,(-11 / 10 : ℝ) * u),⟨⟨hu0,hu1⟩,⟨hv0,hv1⟩,?_,?_⟩,?_⟩
  · dsimp only; linear_combination ((1331 / 1000 : ℝ) * u + (44 / 25 : ℝ)) * huRoot
  · dsimp only; linear_combination ((-363 / 400 : ℝ) * u + (-6 / 5 : ℝ)) * huRoot
  · rintro ⟨x,y⟩ ⟨hxBox,hyBox,hx,hy⟩
    dsimp only at hx hy
    have hleft : 0 ≤ x := hxBox.1
    have hright : x ≤ 1 := hxBox.2
    have other : y = (-11 / 10 : ℝ) * x := by linear_combination (-3 / 7 : ℝ) * hx - (22 / 35 : ℝ) * hy
    have resultant : (14 / 5 : ℝ) * x^1 + (7 / 4 : ℝ) * y^2 = 0 := by
      linear_combination (1 / 2 : ℝ) * hx - (8 / 5 : ℝ) * hy
    try rw [other] at resultant
    have productZero : ((1 : ℝ) * x) * ((847 / 400 : ℝ) * x + (14 / 5 : ℝ)) = 0 := by
      linear_combination resultant
    have restNonzero : (847 / 400 : ℝ) * x + (14 / 5 : ℝ) ≠ 0 := by
      intro hzero
      have hpos : 0 < (847 / 400 : ℝ) * x + (14 / 5 : ℝ) := by
        have hpos : 0 < (847 / 400 : ℝ) * x + (14 / 5 : ℝ) := by
          have hL : 0 ≤ (x - (0 : ℝ)) := sub_nonneg.mpr hleft
          have hR : 0 ≤ ((1 : ℝ) - x) := sub_nonneg.mpr hright
          rcases eq_or_lt_of_le hleft with he | he
          · rw [← he]
            norm_num
          · have hL' : 0 < (x - (0 : ℝ)) := sub_pos.mpr he
            rw [show (847 / 400 : ℝ) * x + (14 / 5 : ℝ) = (1967 / 400 : ℝ) * (x - (0 : ℝ))^1 * ((1 : ℝ) - x)^0 + ((14 / 5 : ℝ) * (x - (0 : ℝ))^0 * ((1 : ℝ) - x)^1) by ring]
            exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
        exact hpos
      linarith only [hpos, hzero]
    have xroot := (mul_eq_zero.mp productZero).resolve_right restNonzero
    have eq : x=u := by linarith only [xroot,huRoot]
    apply Prod.ext eq
    dsimp only
    rw [other] ; try rw [eq]

theorem crossingA2B1Equations30 :
    ∃! w : ℝ × ℝ, w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.2 ∈ Set.Icc (0:ℝ) 1 ∧
      ((89 / 80 : ℝ) * w.2^2 + (-17 / 40 : ℝ) * w.2^1 + (-3 / 16 : ℝ) = 0) ∧
      ((-7 / 4 : ℝ) * w.1^1 + (-29 / 40 : ℝ) * w.2^2 + (37 / 20 : ℝ) * w.2^1 + (-3 / 8 : ℝ) = 0) := by
  let u : ℝ := (-6233 / 55447 : ℝ) + (1 / 776258 : ℝ) * Real.sqrt (99820134400 : ℝ)
  have rLo : (7898581 / 25 : ℝ) ≤ Real.sqrt (99820134400 : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have rHi : Real.sqrt (99820134400 : ℝ) ≤ (1263773 / 4 : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  have hleft : (29 / 100 : ℝ) ≤ u := by dsimp [u]; linarith only [rLo, rHi]
  have hright : u ≤ (3 / 10 : ℝ) := by dsimp [u]; linarith only [rLo, rHi]
  have hu0 : 0 ≤ u := by linarith only [hleft]
  have hu1 : u ≤ 1 := by linarith only [hright]
  have root := Real.sq_sqrt (show 0 ≤ (99820134400 : ℝ) by norm_num)
  have huRoot : (388129 : ℝ) * u^2 + (87262 : ℝ) * u + (-59391 : ℝ) = 0 := by dsimp [u]; nlinarith only [root]
  have hv0 : 0 ≤ (89 / 80 : ℝ) * u + (177 / 560 : ℝ) := by
    apply le_of_lt
    have hpos : 0 < (89 / 80 : ℝ) * u + (177 / 560 : ℝ) := by
      have hL : 0 ≤ (u - (29 / 100 : ℝ)) := sub_nonneg.mpr hleft
      have hR : 0 ≤ ((3 / 10 : ℝ) - u) := sub_nonneg.mpr hright
      rcases eq_or_lt_of_le hleft with he | he
      · rw [← he]
        norm_num
      · have hL' : 0 < (u - (29 / 100 : ℝ)) := sub_pos.mpr he
        rw [show (89 / 80 : ℝ) * u + (177 / 560 : ℝ) = (3639 / 56 : ℝ) * (u - (29 / 100 : ℝ))^1 * ((3 / 10 : ℝ) - u)^0 + ((35767 / 560 : ℝ) * (u - (29 / 100 : ℝ))^0 * ((3 / 10 : ℝ) - u)^1) by ring]
        exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    exact hpos
  have hv1 : (89 / 80 : ℝ) * u + (177 / 560 : ℝ) ≤ 1 := by
    have p : 0 < (-89 / 80 : ℝ) * u + (383 / 560 : ℝ) := by
      have hpos : 0 < (-89 / 80 : ℝ) * u + (383 / 560 : ℝ) := by
        have hL : 0 ≤ (u - (29 / 100 : ℝ)) := sub_nonneg.mpr hleft
        have hR : 0 ≤ ((3 / 10 : ℝ) - u) := sub_nonneg.mpr hright
        rcases eq_or_lt_of_le hleft with he | he
        · rw [← he]
          norm_num
        · have hL' : 0 < (u - (29 / 100 : ℝ)) := sub_pos.mpr he
          rw [show (-89 / 80 : ℝ) * u + (383 / 560 : ℝ) = (1961 / 56 : ℝ) * (u - (29 / 100 : ℝ))^1 * ((3 / 10 : ℝ) - u)^0 + ((20233 / 560 : ℝ) * (u - (29 / 100 : ℝ))^0 * ((3 / 10 : ℝ) - u)^1) by ring]
          exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
      exact hpos
    linarith only [p]
  refine ⟨(u,(89 / 80 : ℝ) * u + (177 / 560 : ℝ)),⟨⟨hu0,hu1⟩,⟨hv0,hv1⟩,?_,?_⟩,?_⟩
  · dsimp only; linear_combination ((89 / 25088000 : ℝ)) * huRoot
  · dsimp only; linear_combination ((-29 / 12544000 : ℝ)) * huRoot
  · rintro ⟨x,y⟩ ⟨hxBox,hyBox,hx,hy⟩
    dsimp only at hx hy
    have hleft : 0 ≤ x := hxBox.1
    have hright : x ≤ 1 := hxBox.2
    have other : y = (89 / 80 : ℝ) * x + (177 / 560 : ℝ) := by linear_combination (29 / 70 : ℝ) * hx - (-89 / 140 : ℝ) * hy
    have resultant : (119 / 160 : ℝ) * x^1 + (-7 / 4 : ℝ) * y^2 + (81 / 160 : ℝ) = 0 := by
      linear_combination (-37 / 20 : ℝ) * hx - (17 / 40 : ℝ) * hy
    try rw [other] at resultant
    have productZero : ((388129 : ℝ) * x^2 + (87262 : ℝ) * x + (-59391 : ℝ)) * ((-1 / 179200 : ℝ)) = 0 := by
      linear_combination resultant
    have restNonzero : (-1 / 179200 : ℝ) ≠ 0 := by
      intro hzero
      have hpos : 0 < (1 / 179200 : ℝ) := by
        have hpos : 0 < (1 / 179200 : ℝ) := by
          norm_num
        exact hpos
      linarith only [hpos, hzero]
    have xroot := (mul_eq_zero.mp productZero).resolve_right restNonzero
    have difference : (x-u)*((388129 : ℝ)*(x+u)+(87262 : ℝ))=0 := by
      linear_combination xroot-huRoot
    have otherNonzero : (388129 : ℝ)*(x+u)+(87262 : ℝ) ≠ 0 := by
      intro zero
      have exclusion : (-59391 : ℝ) - (388129 : ℝ)*x*u=0 := by
        linear_combination xroot-x*zero
      nlinarith only [exclusion,mul_nonneg hleft hu0]
    have eq : x=u := sub_eq_zero.mp ((mul_eq_zero.mp difference).resolve_right otherNonzero)
    apply Prod.ext eq
    dsimp only
    rw [other] ; try rw [eq]

theorem crossingA2B2Equations30 :
    ∃! w : ℝ × ℝ, w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.2 ∈ Set.Icc (0:ℝ) 1 ∧
      ((-21 / 16 : ℝ) * w.2^1 + (21 / 16 : ℝ) = 0) ∧
      ((-7 / 4 : ℝ) * w.1^1 + (-7 / 8 : ℝ) * w.2^1 + (21 / 8 : ℝ) = 0) := by
  let u : ℝ := (1 : ℝ)
  have hu0 : 0 ≤ u := by norm_num [u]
  have hu1 : u ≤ 1 := by norm_num [u]
  have huRoot : (1 : ℝ) * u + (-1 : ℝ) = 0 := by norm_num [u]
  have hv0 : 0 ≤ (1 : ℝ) := by norm_num [u]
  have hv1 : (1 : ℝ) ≤ 1 := by norm_num [u]
  refine ⟨(u,(1 : ℝ)),⟨⟨hu0,hu1⟩,⟨hv0,hv1⟩,?_,?_⟩,?_⟩
  · dsimp only; linear_combination ((0 : ℝ)) * huRoot
  · dsimp only; linear_combination ((-7 / 4 : ℝ)) * huRoot
  · rintro ⟨x,y⟩ ⟨hxBox,hyBox,hx,hy⟩
    dsimp only at hx hy
    have hleft : 0 ≤ x := hxBox.1
    have hright : x ≤ 1 := hxBox.2
    have other : y = (1 : ℝ) := by linear_combination (-16 / 21 : ℝ) * hx
    have resultant : (147 / 64 : ℝ) * x^1 + (-147 / 64 : ℝ) = 0 := by
      linear_combination (7 / 8 : ℝ) * hx - (21 / 16 : ℝ) * hy

    have productZero : ((1 : ℝ) * x + (-1 : ℝ)) * ((147 / 64 : ℝ)) = 0 := by
      linear_combination resultant
    have restNonzero : (147 / 64 : ℝ) ≠ 0 := by
      intro hzero
      have hpos : 0 < (147 / 64 : ℝ) := by
        have hpos : 0 < (147 / 64 : ℝ) := by
          norm_num
        exact hpos
      linarith only [hpos, hzero]
    have xroot := (mul_eq_zero.mp productZero).resolve_right restNonzero
    have eq : x=u := by linarith only [xroot,huRoot]
    apply Prod.ext eq
    dsimp only
    rw [other]

theorem crossingA2B3Equations30 :
    ∃! w : ℝ × ℝ, w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.2 ∈ Set.Icc (0:ℝ) 1 ∧
      ((1 / 80 : ℝ) * w.2^2 + (47 / 40 : ℝ) * w.2^1 + (-3 / 16 : ℝ) = 0) ∧
      ((-7 / 4 : ℝ) * w.1^1 + (59 / 40 : ℝ) * w.2^2 + (-27 / 20 : ℝ) * w.2^1 + (13 / 8 : ℝ) = 0) := by
  let u : ℝ := (26415 / 7 : ℝ) + (-1 / 98 : ℝ) * Real.sqrt (136699494400 : ℝ)
  have rLo : (18486447 / 50 : ℝ) ≤ Real.sqrt (136699494400 : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have rHi : Real.sqrt (136699494400 : ℝ) ≤ (7394579 / 20 : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  have hleft : (41 / 50 : ℝ) ≤ u := by dsimp [u]; linarith only [rLo, rHi]
  have hright : u ≤ (83 / 100 : ℝ) := by dsimp [u]; linarith only [rLo, rHi]
  have hu0 : 0 ≤ u := by linarith only [hleft]
  have hu1 : u ≤ 1 := by linarith only [hright]
  have root := Real.sq_sqrt (show 0 ≤ (136699494400 : ℝ) by norm_num)
  have huRoot : (49 : ℝ) * u^2 + (-369810 : ℝ) * u + (305825 : ℝ) = 0 := by dsimp [u]; nlinarith only [root]
  have hv0 : 0 ≤ (-1 / 80 : ℝ) * u + (19 / 112 : ℝ) := by
    apply le_of_lt
    have hpos : 0 < (-1 / 80 : ℝ) * u + (19 / 112 : ℝ) := by
      have hL : 0 ≤ (u - (41 / 50 : ℝ)) := sub_nonneg.mpr hleft
      have hR : 0 ≤ ((83 / 100 : ℝ) - u) := sub_nonneg.mpr hright
      rcases eq_or_lt_of_le hleft with he | he
      · rw [← he]
        norm_num
      · have hL' : 0 < (u - (41 / 50 : ℝ)) := sub_pos.mpr he
        rw [show (-1 / 80 : ℝ) * u + (19 / 112 : ℝ) = (8919 / 560 : ℝ) * (u - (41 / 50 : ℝ))^1 * ((83 / 100 : ℝ) - u)^0 + ((4463 / 280 : ℝ) * (u - (41 / 50 : ℝ))^0 * ((83 / 100 : ℝ) - u)^1) by ring]
        exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    exact hpos
  have hv1 : (-1 / 80 : ℝ) * u + (19 / 112 : ℝ) ≤ 1 := by
    have p : 0 < (1 / 80 : ℝ) * u + (93 / 112 : ℝ) := by
      have hpos : 0 < (1 / 80 : ℝ) * u + (93 / 112 : ℝ) := by
        have hL : 0 ≤ (u - (41 / 50 : ℝ)) := sub_nonneg.mpr hleft
        have hR : 0 ≤ ((83 / 100 : ℝ) - u) := sub_nonneg.mpr hright
        rcases eq_or_lt_of_le hleft with he | he
        · rw [← he]
          norm_num
        · have hL' : 0 < (u - (41 / 50 : ℝ)) := sub_pos.mpr he
          rw [show (1 / 80 : ℝ) * u + (93 / 112 : ℝ) = (47081 / 560 : ℝ) * (u - (41 / 50 : ℝ))^1 * ((83 / 100 : ℝ) - u)^0 + ((23537 / 280 : ℝ) * (u - (41 / 50 : ℝ))^0 * ((83 / 100 : ℝ) - u)^1) by ring]
          exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
      exact hpos
    linarith only [p]
  refine ⟨(u,(-1 / 80 : ℝ) * u + (19 / 112 : ℝ)),⟨⟨hu0,hu1⟩,⟨hv0,hv1⟩,?_,?_⟩,?_⟩
  · dsimp only; linear_combination ((1 / 25088000 : ℝ)) * huRoot
  · dsimp only; linear_combination ((59 / 12544000 : ℝ)) * huRoot
  · rintro ⟨x,y⟩ ⟨hxBox,hyBox,hx,hy⟩
    dsimp only at hx hy
    have hleft : 0 ≤ x := hxBox.1
    have hright : x ≤ 1 := hxBox.2
    have other : y = (-1 / 80 : ℝ) * x + (19 / 112 : ℝ) := by linear_combination (59 / 70 : ℝ) * hx - (1 / 140 : ℝ) * hy
    have resultant : (-329 / 160 : ℝ) * x^1 + (7 / 4 : ℝ) * y^2 + (53 / 32 : ℝ) = 0 := by
      linear_combination (27 / 20 : ℝ) * hx - (-47 / 40 : ℝ) * hy
    try rw [other] at resultant
    have productZero : ((49 : ℝ) * x^2 + (-369810 : ℝ) * x + (305825 : ℝ)) * ((1 / 179200 : ℝ)) = 0 := by
      linear_combination resultant
    have restNonzero : (1 / 179200 : ℝ) ≠ 0 := by
      intro hzero
      have hpos : 0 < (1 / 179200 : ℝ) := by
        have hpos : 0 < (1 / 179200 : ℝ) := by
          norm_num
        exact hpos
      linarith only [hpos, hzero]
    have xroot := (mul_eq_zero.mp productZero).resolve_right restNonzero
    have difference : (x-u)*((49 : ℝ)*(x+u)+(-369810 : ℝ))=0 := by
      linear_combination xroot-huRoot
    have otherNonzero : (49 : ℝ)*(x+u)+(-369810 : ℝ) ≠ 0 := by
      intro zero
      linarith only [zero,hright,hu1]
    have eq : x=u := sub_eq_zero.mp ((mul_eq_zero.mp difference).resolve_right otherNonzero)
    apply Prod.ext eq
    dsimp only
    rw [other] ; try rw [eq]

theorem crossingA3B1Equations30 :
    ∃! w : ℝ × ℝ, w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.2 ∈ Set.Icc (0:ℝ) 1 ∧
      ((-11 / 10 : ℝ) * w.1^2 + (8 / 5 : ℝ) * w.1^1 + (89 / 80 : ℝ) * w.2^2 + (-17 / 40 : ℝ) * w.2^1 + (-3 / 16 : ℝ) = 0) ∧
      ((3 / 4 : ℝ) * w.1^2 + (1 / 2 : ℝ) * w.1^1 + (-29 / 40 : ℝ) * w.2^2 + (37 / 20 : ℝ) * w.2^1 + (-3 / 8 : ℝ) = 0) := by
  let u : ℝ := (-47 : ℝ) + (1 / 2 : ℝ) * Real.sqrt (8896 : ℝ)
  have rLo : (9431 / 100 : ℝ) ≤ Real.sqrt (8896 : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have rHi : Real.sqrt (8896 : ℝ) ≤ (2358 / 25 : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  have hleft : (3 / 20 : ℝ) ≤ u := by dsimp [u]; linarith only [rLo, rHi]
  have hright : u ≤ (4 / 25 : ℝ) := by dsimp [u]; linarith only [rLo, rHi]
  have hu0 : 0 ≤ u := by linarith only [hleft]
  have hu1 : u ≤ 1 := by linarith only [hright]
  have root := Real.sq_sqrt (show 0 ≤ (8896 : ℝ) by norm_num)
  have huRoot : (1 : ℝ) * u^2 + (94 : ℝ) * u + (-15 : ℝ) = 0 := by dsimp [u]; nlinarith only [root]
  have hv0 : 0 ≤ (-59 / 2800 : ℝ) * u^2 + (-1373 / 1400 : ℝ) * u + (177 / 560 : ℝ) := by
    apply le_of_lt
    have hpos : 0 < (-59 / 2800 : ℝ) * u^2 + (-1373 / 1400 : ℝ) * u + (177 / 560 : ℝ) := by
      have hL : 0 ≤ (u - (3 / 20 : ℝ)) := sub_nonneg.mpr hleft
      have hR : 0 ≤ ((4 / 25 : ℝ) - u) := sub_nonneg.mpr hright
      rcases eq_or_lt_of_le hleft with he | he
      · rw [← he]
        norm_num
      · have hL' : 0 < (u - (3 / 20 : ℝ)) := sub_pos.mpr he
        rw [show (-59 / 2800 : ℝ) * u^2 + (-1373 / 1400 : ℝ) * u + (177 / 560 : ℝ) = (277581 / 175 : ℝ) * (u - (3 / 20 : ℝ))^2 * ((4 / 25 : ℝ) - u)^0 + ((32711 / 10 : ℝ) * (u - (3 / 20 : ℝ))^1 * ((4 / 25 : ℝ) - u)^1 + (188709 / 112 : ℝ) * (u - (3 / 20 : ℝ))^0 * ((4 / 25 : ℝ) - u)^2) by ring]
        exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    exact hpos
  have hv1 : (-59 / 2800 : ℝ) * u^2 + (-1373 / 1400 : ℝ) * u + (177 / 560 : ℝ) ≤ 1 := by
    have p : 0 < (59 / 2800 : ℝ) * u^2 + (1373 / 1400 : ℝ) * u + (383 / 560 : ℝ) := by
      have hpos : 0 < (59 / 2800 : ℝ) * u^2 + (1373 / 1400 : ℝ) * u + (383 / 560 : ℝ) := by
        have hL : 0 ≤ (u - (3 / 20 : ℝ)) := sub_nonneg.mpr hleft
        have hR : 0 ≤ ((4 / 25 : ℝ) - u) := sub_nonneg.mpr hright
        rcases eq_or_lt_of_le hleft with he | he
        · rw [← he]
          norm_num
        · have hL' : 0 < (u - (3 / 20 : ℝ)) := sub_pos.mpr he
          rw [show (59 / 2800 : ℝ) * u^2 + (1373 / 1400 : ℝ) * u + (383 / 560 : ℝ) = (1472419 / 175 : ℝ) * (u - (3 / 20 : ℝ))^2 * ((4 / 25 : ℝ) - u)^0 + ((167289 / 10 : ℝ) * (u - (3 / 20 : ℝ))^1 * ((4 / 25 : ℝ) - u)^1 + (931291 / 112 : ℝ) * (u - (3 / 20 : ℝ))^0 * ((4 / 25 : ℝ) - u)^2) by ring]
          exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
      exact hpos
    linarith only [p]
  refine ⟨(u,(-59 / 2800 : ℝ) * u^2 + (-1373 / 1400 : ℝ) * u + (177 / 560 : ℝ)),⟨⟨hu0,hu1⟩,⟨hv0,hv1⟩,?_,?_⟩,?_⟩
  · dsimp only; linear_combination ((309809 / 627200000 : ℝ) * u^2 + (-141777 / 313600000 : ℝ) * u + (1761933 / 125440000 : ℝ)) * huRoot
  · dsimp only; linear_combination ((-100949 / 313600000 : ℝ) * u^2 + (46197 / 156800000 : ℝ) * u + (-574113 / 62720000 : ℝ)) * huRoot
  · rintro ⟨x,y⟩ ⟨hxBox,hyBox,hx,hy⟩
    dsimp only at hx hy
    have hleft : 0 ≤ x := hxBox.1
    have hright : x ≤ 1 := hxBox.2
    have other : y = (-59 / 2800 : ℝ) * x^2 + (-1373 / 1400 : ℝ) * x + (177 / 560 : ℝ) := by linear_combination (29 / 70 : ℝ) * hx - (-89 / 140 : ℝ) * hy
    have resultant : (1373 / 800 : ℝ) * x^2 + (-1269 / 400 : ℝ) * x^1 + (-7 / 4 : ℝ) * y^2 + (81 / 160 : ℝ) = 0 := by
      linear_combination (-37 / 20 : ℝ) * hx - (17 / 40 : ℝ) * hy
    try rw [other] at resultant
    have productZero : ((1 : ℝ) * x^2 + (94 : ℝ) * x + (-15 : ℝ)) * ((-3481 / 4480000 : ℝ) * x^2 + (1593 / 2240000 : ℝ) * x + (-19797 / 896000 : ℝ)) = 0 := by
      linear_combination resultant
    have restNonzero : (-3481 / 4480000 : ℝ) * x^2 + (1593 / 2240000 : ℝ) * x + (-19797 / 896000 : ℝ) ≠ 0 := by
      intro hzero
      have hpos : 0 < (3481 / 4480000 : ℝ) * x^2 + (-1593 / 2240000 : ℝ) * x + (19797 / 896000 : ℝ) := by
        have hpos : 0 < (3481 / 4480000 : ℝ) * x^2 + (-1593 / 2240000 : ℝ) * x + (19797 / 896000 : ℝ) := by
          have hL : 0 ≤ (x - (0 : ℝ)) := sub_nonneg.mpr hleft
          have hR : 0 ≤ ((1 : ℝ) - x) := sub_nonneg.mpr hright
          rcases eq_or_lt_of_le hleft with he | he
          · rw [← he]
            norm_num
          · have hL' : 0 < (x - (0 : ℝ)) := sub_pos.mpr he
            rw [show (3481 / 4480000 : ℝ) * x^2 + (-1593 / 2240000 : ℝ) * x + (19797 / 896000 : ℝ) = (1241 / 56000 : ℝ) * (x - (0 : ℝ))^2 * ((1 : ℝ) - x)^0 + ((6087 / 140000 : ℝ) * (x - (0 : ℝ))^1 * ((1 : ℝ) - x)^1 + (19797 / 896000 : ℝ) * (x - (0 : ℝ))^0 * ((1 : ℝ) - x)^2) by ring]
            exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
        exact hpos
      linarith only [hpos, hzero]
    have xroot := (mul_eq_zero.mp productZero).resolve_right restNonzero
    have difference : (x-u)*((1 : ℝ)*(x+u)+(94 : ℝ))=0 := by
      linear_combination xroot-huRoot
    have otherNonzero : (1 : ℝ)*(x+u)+(94 : ℝ) ≠ 0 := by
      intro zero
      have exclusion : (-15 : ℝ) - (1 : ℝ)*x*u=0 := by
        linear_combination xroot-x*zero
      nlinarith only [exclusion,mul_nonneg hleft hu0]
    have eq : x=u := sub_eq_zero.mp ((mul_eq_zero.mp difference).resolve_right otherNonzero)
    apply Prod.ext eq
    dsimp only
    rw [other] ; try rw [eq]

theorem crossingA3B2Equations30 :
    ∃! w : ℝ × ℝ, w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.2 ∈ Set.Icc (0:ℝ) 1 ∧
      ((-11 / 10 : ℝ) * w.1^2 + (8 / 5 : ℝ) * w.1^1 + (-21 / 16 : ℝ) * w.2^1 + (-3 / 16 : ℝ) = 0) ∧
      ((3 / 4 : ℝ) * w.1^2 + (1 / 2 : ℝ) * w.1^1 + (-7 / 8 : ℝ) * w.2^1 + (-3 / 8 : ℝ) = 0) := by
  let u : ℝ := (17 / 89 : ℝ) + (1 / 178 : ℝ) * Real.sqrt (6496 : ℝ)
  have rLo : (8059 / 100 : ℝ) ≤ Real.sqrt (6496 : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have rHi : Real.sqrt (6496 : ℝ) ≤ (403 / 5 : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  have hleft : (16 / 25 : ℝ) ≤ u := by dsimp [u]; linarith only [rLo, rHi]
  have hright : u ≤ (13 / 20 : ℝ) := by dsimp [u]; linarith only [rLo, rHi]
  have hu0 : 0 ≤ u := by linarith only [hleft]
  have hu1 : u ≤ 1 := by linarith only [hright]
  have root := Real.sq_sqrt (show 0 ≤ (6496 : ℝ) by norm_num)
  have huRoot : (89 : ℝ) * u^2 + (-34 : ℝ) * u + (-15 : ℝ) = 0 := by dsimp [u]; nlinarith only [root]
  have hv0 : 0 ≤ (-88 / 105 : ℝ) * u^2 + (128 / 105 : ℝ) * u + (-1 / 7 : ℝ) := by
    apply le_of_lt
    have hpos : 0 < (-88 / 105 : ℝ) * u^2 + (128 / 105 : ℝ) * u + (-1 / 7 : ℝ) := by
      have hL : 0 ≤ (u - (16 / 25 : ℝ)) := sub_nonneg.mpr hleft
      have hR : 0 ≤ ((13 / 20 : ℝ) - u) := sub_nonneg.mpr hright
      rcases eq_or_lt_of_le hleft with he | he
      · rw [← he]
        norm_num
      · have hL' : 0 < (u - (16 / 25 : ℝ)) := sub_pos.mpr he
        rw [show (-88 / 105 : ℝ) * u^2 + (128 / 105 : ℝ) * u + (-1 / 7 : ℝ) = (20680 / 7 : ℝ) * (u - (16 / 25 : ℝ))^2 * ((13 / 20 : ℝ) - u)^0 + ((123808 / 21 : ℝ) * (u - (16 / 25 : ℝ))^1 * ((13 / 20 : ℝ) - u)^1 + (308752 / 105 : ℝ) * (u - (16 / 25 : ℝ))^0 * ((13 / 20 : ℝ) - u)^2) by ring]
        exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    exact hpos
  have hv1 : (-88 / 105 : ℝ) * u^2 + (128 / 105 : ℝ) * u + (-1 / 7 : ℝ) ≤ 1 := by
    have p : 0 < (88 / 105 : ℝ) * u^2 + (-128 / 105 : ℝ) * u + (8 / 7 : ℝ) := by
      have hpos : 0 < (88 / 105 : ℝ) * u^2 + (-128 / 105 : ℝ) * u + (8 / 7 : ℝ) := by
        have hL : 0 ≤ (u - (16 / 25 : ℝ)) := sub_nonneg.mpr hleft
        have hR : 0 ≤ ((13 / 20 : ℝ) - u) := sub_nonneg.mpr hright
        rcases eq_or_lt_of_le hleft with he | he
        · rw [← he]
          norm_num
        · have hL' : 0 < (u - (16 / 25 : ℝ)) := sub_pos.mpr he
          rw [show (88 / 105 : ℝ) * u^2 + (-128 / 105 : ℝ) * u + (8 / 7 : ℝ) = (49320 / 7 : ℝ) * (u - (16 / 25 : ℝ))^2 * ((13 / 20 : ℝ) - u)^0 + ((296192 / 21 : ℝ) * (u - (16 / 25 : ℝ))^1 * ((13 / 20 : ℝ) - u)^1 + (741248 / 105 : ℝ) * (u - (16 / 25 : ℝ))^0 * ((13 / 20 : ℝ) - u)^2) by ring]
          exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
      exact hpos
    linarith only [p]
  refine ⟨(u,(-88 / 105 : ℝ) * u^2 + (128 / 105 : ℝ) * u + (-1 / 7 : ℝ)),⟨⟨hu0,hu1⟩,⟨hv0,hv1⟩,?_,?_⟩,?_⟩
  · dsimp only; linear_combination ((0 : ℝ)) * huRoot
  · dsimp only; linear_combination ((1 / 60 : ℝ)) * huRoot
  · rintro ⟨x,y⟩ ⟨hxBox,hyBox,hx,hy⟩
    dsimp only at hx hy
    have hleft : 0 ≤ x := hxBox.1
    have hright : x ≤ 1 := hxBox.2
    have other : y = (-88 / 105 : ℝ) * x^2 + (128 / 105 : ℝ) * x + (-1 / 7 : ℝ) := by linear_combination (-16 / 21 : ℝ) * hx
    have resultant : (-623 / 320 : ℝ) * x^2 + (119 / 160 : ℝ) * x^1 + (21 / 64 : ℝ) = 0 := by
      linear_combination (7 / 8 : ℝ) * hx - (21 / 16 : ℝ) * hy

    have productZero : ((89 : ℝ) * x^2 + (-34 : ℝ) * x + (-15 : ℝ)) * ((-7 / 320 : ℝ)) = 0 := by
      linear_combination resultant
    have restNonzero : (-7 / 320 : ℝ) ≠ 0 := by
      intro hzero
      have hpos : 0 < (7 / 320 : ℝ) := by
        have hpos : 0 < (7 / 320 : ℝ) := by
          norm_num
        exact hpos
      linarith only [hpos, hzero]
    have xroot := (mul_eq_zero.mp productZero).resolve_right restNonzero
    have difference : (x-u)*((89 : ℝ)*(x+u)+(-34 : ℝ))=0 := by
      linear_combination xroot-huRoot
    have otherNonzero : (89 : ℝ)*(x+u)+(-34 : ℝ) ≠ 0 := by
      intro zero
      have exclusion : (-15 : ℝ) - (89 : ℝ)*x*u=0 := by
        linear_combination xroot-x*zero
      nlinarith only [exclusion,mul_nonneg hleft hu0]
    have eq : x=u := sub_eq_zero.mp ((mul_eq_zero.mp difference).resolve_right otherNonzero)
    apply Prod.ext eq
    dsimp only
    rw [other] ; try rw [eq]

theorem crossingA3B3Equations30 :
    ∃! w : ℝ × ℝ, w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.2 ∈ Set.Icc (0:ℝ) 1 ∧
      ((-11 / 10 : ℝ) * w.1^2 + (8 / 5 : ℝ) * w.1^1 + (1 / 80 : ℝ) * w.2^2 + (47 / 40 : ℝ) * w.2^1 + (-27 / 16 : ℝ) = 0) ∧
      ((3 / 4 : ℝ) * w.1^2 + (1 / 2 : ℝ) * w.1^1 + (59 / 40 : ℝ) * w.2^2 + (-27 / 20 : ℝ) * w.2^1 + (-11 / 8 : ℝ) = 0) := by
  let u : ℝ := (1 : ℝ)
  have hu0 : 0 ≤ u := by norm_num [u]
  have hu1 : u ≤ 1 := by norm_num [u]
  have huRoot : (1 : ℝ) * u + (-1 : ℝ) = 0 := by norm_num [u]
  have hv0 : 0 ≤ (373 / 400 : ℝ) * u^2 + (-269 / 200 : ℝ) * u + (113 / 80 : ℝ) := by norm_num [u]
  have hv1 : (373 / 400 : ℝ) * u^2 + (-269 / 200 : ℝ) * u + (113 / 80 : ℝ) ≤ 1 := by norm_num [u]
  refine ⟨(u,(373 / 400 : ℝ) * u^2 + (-269 / 200 : ℝ) * u + (113 / 80 : ℝ)),⟨⟨hu0,hu1⟩,⟨hv0,hv1⟩,?_,?_⟩,?_⟩
  · dsimp only; linear_combination ((139129 / 12800000 : ℝ) * u^3 + (-262219 / 12800000 : ℝ) * u^2 + (78703 / 2560000 : ℝ) * u + (1471 / 512000 : ℝ)) * huRoot
  · dsimp only; linear_combination ((8208611 / 6400000 : ℝ) * u^3 + (-15470921 / 6400000 : ℝ) * u^2 + (4643477 / 1280000 : ℝ) * u + (86789 / 256000 : ℝ)) * huRoot
  · rintro ⟨x,y⟩ ⟨hxBox,hyBox,hx,hy⟩
    dsimp only at hx hy
    have hleft : 0 ≤ x := hxBox.1
    have hright : x ≤ 1 := hxBox.2
    have other : y = (373 / 400 : ℝ) * x^2 + (-269 / 200 : ℝ) * x + (113 / 80 : ℝ) := by linear_combination (59 / 70 : ℝ) * hx - (1 / 140 : ℝ) * hy
    have resultant : (-483 / 800 : ℝ) * x^2 + (1099 / 400 : ℝ) * x^1 + (7 / 4 : ℝ) * y^2 + (-623 / 160 : ℝ) = 0 := by
      linear_combination (27 / 20 : ℝ) * hx - (-47 / 40 : ℝ) * hy
    try rw [other] at resultant
    have productZero : ((1 : ℝ) * x + (-1 : ℝ)) * ((973903 / 640000 : ℝ) * x^3 + (-1835533 / 640000 : ℝ) * x^2 + (550921 / 128000 : ℝ) * x + (10297 / 25600 : ℝ)) = 0 := by
      linear_combination resultant
    have restNonzero : (973903 / 640000 : ℝ) * x^3 + (-1835533 / 640000 : ℝ) * x^2 + (550921 / 128000 : ℝ) * x + (10297 / 25600 : ℝ) ≠ 0 := by
      intro hzero
      have hpos : 0 < (973903 / 640000 : ℝ) * x^3 + (-1835533 / 640000 : ℝ) * x^2 + (550921 / 128000 : ℝ) * x + (10297 / 25600 : ℝ) := by
        have hpos : 0 < (973903 / 640000 : ℝ) * x^3 + (-1835533 / 640000 : ℝ) * x^2 + (550921 / 128000 : ℝ) * x + (10297 / 25600 : ℝ) := by
          have hL : 0 ≤ (x - (0 : ℝ)) := sub_nonneg.mpr hleft
          have hR : 0 ≤ ((1 : ℝ) - x) := sub_nonneg.mpr hright
          rcases eq_or_lt_of_le hleft with he | he
          · rw [← he]
            norm_num
          · have hL' : 0 < (x - (0 : ℝ)) := sub_pos.mpr he
            rw [show (973903 / 640000 : ℝ) * x^3 + (-1835533 / 640000 : ℝ) * x^2 + (550921 / 128000 : ℝ) * x + (10297 / 25600 : ℝ) = (84 / 25 : ℝ) * (x - (0 : ℝ))^3 * ((1 : ℝ) - x)^0 + ((17367 / 2500 : ℝ) * (x - (0 : ℝ))^2 * ((1 : ℝ) - x)^1 + (22043 / 4000 : ℝ) * (x - (0 : ℝ))^1 * ((1 : ℝ) - x)^2 + (10297 / 25600 : ℝ) * (x - (0 : ℝ))^0 * ((1 : ℝ) - x)^3) by ring]
            exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
        exact hpos
      linarith only [hpos, hzero]
    have xroot := (mul_eq_zero.mp productZero).resolve_right restNonzero
    have eq : x=u := by linarith only [xroot,huRoot]
    apply Prod.ext eq
    dsimp only
    rw [other] ; try rw [eq]

private theorem quadraticBox30 {a b c lo hi t : ℝ}
    (ha : lo≤a ∧ a≤hi) (hb : lo≤b ∧ b≤hi) (hc : lo≤c ∧ c≤hi)
    (t0 : 0≤t) (t1 : t≤1) :
    lo≤(1-t)^2*a+2*(1-t)*t*b+t^2*c ∧ (1-t)^2*a+2*(1-t)*t*b+t^2*c≤hi := by
  have w0 : 0≤(1-t)^2 := sq_nonneg _
  have w1 : 0≤2*(1-t)*t := mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr t1)) t0
  have w2 : 0≤t^2 := sq_nonneg _
  have sum : (1-t)^2 + 2*(1-t)*t + t^2 = 1 := by ring
  constructor
  · nlinarith only [mul_nonneg w0 (sub_nonneg.mpr ha.1),
      mul_nonneg w1 (sub_nonneg.mpr hb.1),mul_nonneg w2 (sub_nonneg.mpr hc.1),
      congrArg (fun x : ℝ => lo*x) sum]
  · nlinarith only [mul_nonneg w0 (sub_nonneg.mpr ha.2),
      mul_nonneg w1 (sub_nonneg.mpr hb.2),mul_nonneg w2 (sub_nonneg.mpr hc.2),
      congrArg (fun x : ℝ => hi*x) sum]

theorem curveBox30 {a b c : Flat30} {xlo xhi ylo yhi t : ℝ}
    (xa : xlo≤a.1 ∧ a.1≤xhi) (xb : xlo≤b.1 ∧ b.1≤xhi) (xc : xlo≤c.1 ∧ c.1≤xhi)
    (ya : ylo≤a.2 ∧ a.2≤yhi) (yb : ylo≤b.2 ∧ b.2≤yhi) (yc : ylo≤c.2 ∧ c.2≤yhi)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (xlo≤(curve30 a b c t).1 ∧ (curve30 a b c t).1≤xhi) ∧
    (ylo≤(curve30 a b c t).2 ∧ (curve30 a b c t).2≤yhi) := by
  exact ⟨quadraticBox30 xa xb xc ht.1 ht.2,quadraticBox30 ya yb yc ht.1 ht.2⟩

theorem arcA1Coordinates30 (t : ℝ) : flatArc30 0 0 t = ((11 / 10 : ℝ) * t^2 + (-8 / 5 : ℝ) * t, (3 / 4 : ℝ) * t^2 + (1 / 2 : ℝ) * t + (-1 / 4 : ℝ)) := by
  apply Prod.ext <;> norm_num [flatArc30,controls30,curve30,rotate30,Prod.smul_fst,Prod.smul_snd] <;> ring

theorem arcA1Box30 {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((-4 / 5 : ℝ) ≤ (flatArc30 0 0 t).1 ∧ (flatArc30 0 0 t).1 ≤ (0 : ℝ)) ∧
    ((-1 / 4 : ℝ) ≤ (flatArc30 0 0 t).2 ∧ (flatArc30 0 0 t).2 ≤ (1 : ℝ)) := by
  apply curveBox30 <;> norm_num [controls30, rotate30] ; assumption

theorem arcA2Coordinates30 (t : ℝ) : flatArc30 0 1 t = ((0 : ℝ), (-7 / 4 : ℝ) * t + (-1 / 4 : ℝ)) := by
  apply Prod.ext <;> norm_num [flatArc30,controls30,curve30,rotate30,Prod.smul_fst,Prod.smul_snd] ; ring

theorem arcA2Box30 {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((0 : ℝ) ≤ (flatArc30 0 1 t).1 ∧ (flatArc30 0 1 t).1 ≤ (0 : ℝ)) ∧
    ((-2 : ℝ) ≤ (flatArc30 0 1 t).2 ∧ (flatArc30 0 1 t).2 ≤ (-1 / 4 : ℝ)) := by
  apply curveBox30 <;> norm_num [controls30, rotate30] ; assumption

theorem arcA3Coordinates30 (t : ℝ) : flatArc30 0 2 t = ((-11 / 10 : ℝ) * t^2 + (8 / 5 : ℝ) * t, (3 / 4 : ℝ) * t^2 + (1 / 2 : ℝ) * t + (-1 / 4 : ℝ)) := by
  apply Prod.ext <;> norm_num [flatArc30,controls30,curve30,rotate30,Prod.smul_fst,Prod.smul_snd] <;> ring

theorem arcA3Box30 {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((0 : ℝ) ≤ (flatArc30 0 2 t).1 ∧ (flatArc30 0 2 t).1 ≤ (4 / 5 : ℝ)) ∧
    ((-1 / 4 : ℝ) ≤ (flatArc30 0 2 t).2 ∧ (flatArc30 0 2 t).2 ≤ (1 : ℝ)) := by
  apply curveBox30 <;> norm_num [controls30, rotate30] ; assumption

theorem arcB1Coordinates30 (t : ℝ) : flatArc30 1 0 t = ((-89 / 80 : ℝ) * t^2 + (17 / 40 : ℝ) * t + (3 / 16 : ℝ), (29 / 40 : ℝ) * t^2 + (-37 / 20 : ℝ) * t + (1 / 8 : ℝ)) := by
  apply Prod.ext <;> norm_num [flatArc30,controls30,curve30,rotate30,Prod.smul_fst,Prod.smul_snd] <;> ring

theorem arcB1Box30 {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((-1 / 2 : ℝ) ≤ (flatArc30 1 0 t).1 ∧ (flatArc30 1 0 t).1 ≤ (2 / 5 : ℝ)) ∧
    ((-1 : ℝ) ≤ (flatArc30 1 0 t).2 ∧ (flatArc30 1 0 t).2 ≤ (1 / 8 : ℝ)) := by
  apply curveBox30 <;> norm_num [controls30, rotate30] ; assumption

theorem arcB2Coordinates30 (t : ℝ) : flatArc30 1 1 t = ((21 / 16 : ℝ) * t + (3 / 16 : ℝ), (7 / 8 : ℝ) * t + (1 / 8 : ℝ)) := by
  apply Prod.ext <;> norm_num [flatArc30,controls30,curve30,rotate30,Prod.smul_fst,Prod.smul_snd] <;> ring

theorem arcB2Box30 {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((3 / 16 : ℝ) ≤ (flatArc30 1 1 t).1 ∧ (flatArc30 1 1 t).1 ≤ (3 / 2 : ℝ)) ∧
    ((1 / 8 : ℝ) ≤ (flatArc30 1 1 t).2 ∧ (flatArc30 1 1 t).2 ≤ (1 : ℝ)) := by
  apply curveBox30 <;> norm_num [controls30, rotate30] ; assumption

theorem arcB3Coordinates30 (t : ℝ) : flatArc30 1 2 t = ((-1 / 80 : ℝ) * t^2 + (-47 / 40 : ℝ) * t + (3 / 16 : ℝ), (-59 / 40 : ℝ) * t^2 + (27 / 20 : ℝ) * t + (1 / 8 : ℝ)) := by
  apply Prod.ext <;> norm_num [flatArc30,controls30,curve30,rotate30,Prod.smul_fst,Prod.smul_snd] <;> ring

theorem arcB3Box30 {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((-1 : ℝ) ≤ (flatArc30 1 2 t).1 ∧ (flatArc30 1 2 t).1 ≤ (3 / 16 : ℝ)) ∧
    ((0 : ℝ) ≤ (flatArc30 1 2 t).2 ∧ (flatArc30 1 2 t).2 ≤ (4 / 5 : ℝ)) := by
  apply curveBox30 <;> norm_num [controls30, rotate30] ; assumption

theorem arcC1Coordinates30 (t : ℝ) : flatArc30 2 0 t = ((1 / 80 : ℝ) * t^2 + (47 / 40 : ℝ) * t + (-3 / 16 : ℝ), (-59 / 40 : ℝ) * t^2 + (27 / 20 : ℝ) * t + (1 / 8 : ℝ)) := by
  apply Prod.ext <;> norm_num [flatArc30,controls30,curve30,rotate30,Prod.smul_fst,Prod.smul_snd] <;> ring

theorem arcC1Box30 {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((-3 / 16 : ℝ) ≤ (flatArc30 2 0 t).1 ∧ (flatArc30 2 0 t).1 ≤ (1 : ℝ)) ∧
    ((0 : ℝ) ≤ (flatArc30 2 0 t).2 ∧ (flatArc30 2 0 t).2 ≤ (4 / 5 : ℝ)) := by
  apply curveBox30 <;> norm_num [controls30, rotate30] ; assumption

theorem arcC2Coordinates30 (t : ℝ) : flatArc30 2 1 t = ((-21 / 16 : ℝ) * t + (-3 / 16 : ℝ), (7 / 8 : ℝ) * t + (1 / 8 : ℝ)) := by
  apply Prod.ext <;> norm_num [flatArc30,controls30,curve30,rotate30,Prod.smul_fst,Prod.smul_snd] <;> ring

theorem arcC2Box30 {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((-3 / 2 : ℝ) ≤ (flatArc30 2 1 t).1 ∧ (flatArc30 2 1 t).1 ≤ (-3 / 16 : ℝ)) ∧
    ((1 / 8 : ℝ) ≤ (flatArc30 2 1 t).2 ∧ (flatArc30 2 1 t).2 ≤ (1 : ℝ)) := by
  apply curveBox30 <;> norm_num [controls30, rotate30] ; assumption

theorem arcC3Coordinates30 (t : ℝ) : flatArc30 2 2 t = ((89 / 80 : ℝ) * t^2 + (-17 / 40 : ℝ) * t + (-3 / 16 : ℝ), (29 / 40 : ℝ) * t^2 + (-37 / 20 : ℝ) * t + (1 / 8 : ℝ)) := by
  apply Prod.ext <;> norm_num [flatArc30,controls30,curve30,rotate30,Prod.smul_fst,Prod.smul_snd] <;> ring

theorem arcC3Box30 {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((-2 / 5 : ℝ) ≤ (flatArc30 2 2 t).1 ∧ (flatArc30 2 2 t).1 ≤ (1 / 2 : ℝ)) ∧
    ((-1 : ℝ) ≤ (flatArc30 2 2 t).2 ∧ (flatArc30 2 2 t).2 ≤ (1 / 8 : ℝ)) := by
  apply curveBox30 <;> norm_num [controls30, rotate30] ; assumption

theorem crossingA1A2Geometry30 :
    ∃! w : ℝ × ℝ, w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.2 ∈ Set.Icc (0:ℝ) 1 ∧
      embedFlat30 (flatArc30 0 0 w.1) = embedFlat30 (flatArc30 0 1 w.2) := by
  have onlyShift {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      {i j : ℤ} (he : flatArc30 0 0 x = flatArc30 0 1 y + period30 i j) :
      (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by
    obtain ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩ := arcA1Box30 hx
    obtain ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩ := arcA2Box30 hy
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    change (flatArc30 0 0 x).1 = (flatArc30 0 1 y).1 + 3*(i:ℝ)/2 at ex
    change (flatArc30 0 0 x).2 = (flatArc30 0 1 y).2 + ((i:ℝ)+2*(j:ℝ)) at ey
    have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [a0,b1,ex]
    have ihi : (i:ℝ) ≤ 2 := by linarith only [a1,b0,ex]
    have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [a2,b3,ey,ihi]
    have jhi : (j:ℝ) ≤ 3 := by linarith only [a3,b2,ey,ilo]
    have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
    have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
    have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
    have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
    have sx0 : (-4 / 5 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [ex,a0,b1]
    have sx1 : 3*(i:ℝ)/2 ≤ (0 : ℝ) := by linarith only [ex,a1,b0]
    have sy0 : (0 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [ey,a2,b3]
    have sy1 : (i:ℝ)+2*(j:ℝ) ≤ (3 : ℝ) := by linarith only [ey,a3,b2]
    interval_cases i <;> interval_cases j <;> norm_num at *
  obtain ⟨w,⟨h1,h2,hx,hy⟩,unique⟩ := crossingA1A2Equations30
  refine ⟨w,⟨h1,h2,?_⟩,?_⟩
  · apply embedFlat_eq30.mpr
    refine ⟨0,0,?_⟩
    rw [arcA1Coordinates30,arcA2Coordinates30]
    apply Prod.ext
    · simp [period30]; linear_combination hx
    · simp [period30]; linear_combination hy
  · rintro ⟨x,y⟩ ⟨h1,h2,h⟩
    obtain ⟨i,j,he⟩ := embedFlat_eq30.mp h
    have shift := onlyShift h1 h2 he
    rw [arcA1Coordinates30,arcA2Coordinates30] at he
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    rcases shift with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · apply unique
      refine ⟨h1,h2,?_,?_⟩
      · dsimp only; simp [period30] at ex; linear_combination ex
      · dsimp only; simp [period30] at ey; linear_combination ey
    · exfalso; apply excludeA1A2Shift130 x y h1.1 h1.2 h2.1 h2.2
      · simp [period30] at ex; linear_combination ex
      · simp [period30] at ey; linear_combination ey

theorem crossingA1A3Geometry30 :
    ∃! w : ℝ × ℝ, w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.2 ∈ Set.Icc (0:ℝ) 1 ∧
      embedFlat30 (flatArc30 0 0 w.1) = embedFlat30 (flatArc30 0 2 w.2) := by
  have onlyShift {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      {i j : ℤ} (he : flatArc30 0 0 x = flatArc30 0 2 y + period30 i j) :
      (i = 0 ∧ j = 0) ∨ (i = -1 ∧ j = 0) ∨ (i = -1 ∧ j = 1) := by
    obtain ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩ := arcA1Box30 hx
    obtain ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩ := arcA3Box30 hy
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    change (flatArc30 0 0 x).1 = (flatArc30 0 2 y).1 + 3*(i:ℝ)/2 at ex
    change (flatArc30 0 0 x).2 = (flatArc30 0 2 y).2 + ((i:ℝ)+2*(j:ℝ)) at ey
    have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [a0,b1,ex]
    have ihi : (i:ℝ) ≤ 2 := by linarith only [a1,b0,ex]
    have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [a2,b3,ey,ihi]
    have jhi : (j:ℝ) ≤ 3 := by linarith only [a3,b2,ey,ilo]
    have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
    have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
    have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
    have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
    have sx0 : (-8 / 5 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [ex,a0,b1]
    have sx1 : 3*(i:ℝ)/2 ≤ (0 : ℝ) := by linarith only [ex,a1,b0]
    have sy0 : (-5 / 4 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [ey,a2,b3]
    have sy1 : (i:ℝ)+2*(j:ℝ) ≤ (5 / 4 : ℝ) := by linarith only [ey,a3,b2]
    interval_cases i <;> interval_cases j <;> norm_num at *
  obtain ⟨w,⟨h1,h2,hx,hy⟩,unique⟩ := crossingA1A3Equations30
  refine ⟨w,⟨h1,h2,?_⟩,?_⟩
  · apply embedFlat_eq30.mpr
    refine ⟨0,0,?_⟩
    rw [arcA1Coordinates30,arcA3Coordinates30]
    apply Prod.ext
    · simp [period30]; linear_combination hx
    · simp [period30]; linear_combination hy
  · rintro ⟨x,y⟩ ⟨h1,h2,h⟩
    obtain ⟨i,j,he⟩ := embedFlat_eq30.mp h
    have shift := onlyShift h1 h2 he
    rw [arcA1Coordinates30,arcA3Coordinates30] at he
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    rcases shift with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · apply unique
      refine ⟨h1,h2,?_,?_⟩
      · dsimp only; simp [period30] at ex; linear_combination ex
      · dsimp only; simp [period30] at ey; linear_combination ey
    · exfalso; apply excludeA1A3Shift130 x y h1.1 h1.2 h2.1 h2.2
      · simp [period30] at ex; linear_combination ex
      · simp [period30] at ey; linear_combination ey
    · exfalso; apply excludeA1A3Shift230 x y h1.1 h1.2 h2.1 h2.2
      · simp [period30] at ex; linear_combination ex
      · simp [period30] at ey; linear_combination ey

theorem crossingA1B1Geometry30 :
    ∃! w : ℝ × ℝ, w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.2 ∈ Set.Icc (0:ℝ) 1 ∧
      embedFlat30 (flatArc30 0 0 w.1) = embedFlat30 (flatArc30 1 0 w.2) := by
  have onlyShift {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      {i j : ℤ} (he : flatArc30 0 0 x = flatArc30 1 0 y + period30 i j) :
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 0) := by
    obtain ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩ := arcA1Box30 hx
    obtain ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩ := arcB1Box30 hy
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    change (flatArc30 0 0 x).1 = (flatArc30 1 0 y).1 + 3*(i:ℝ)/2 at ex
    change (flatArc30 0 0 x).2 = (flatArc30 1 0 y).2 + ((i:ℝ)+2*(j:ℝ)) at ey
    have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [a0,b1,ex]
    have ihi : (i:ℝ) ≤ 2 := by linarith only [a1,b0,ex]
    have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [a2,b3,ey,ihi]
    have jhi : (j:ℝ) ≤ 3 := by linarith only [a3,b2,ey,ilo]
    have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
    have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
    have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
    have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
    have sx0 : (-6 / 5 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [ex,a0,b1]
    have sx1 : 3*(i:ℝ)/2 ≤ (1 / 2 : ℝ) := by linarith only [ex,a1,b0]
    have sy0 : (-3 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [ey,a2,b3]
    have sy1 : (i:ℝ)+2*(j:ℝ) ≤ (2 : ℝ) := by linarith only [ey,a3,b2]
    interval_cases i <;> interval_cases j <;> norm_num at *
  obtain ⟨w,⟨h1,h2,hx,hy⟩,unique⟩ := crossingA1B1Equations30
  refine ⟨w,⟨h1,h2,?_⟩,?_⟩
  · apply embedFlat_eq30.mpr
    refine ⟨0,1,?_⟩
    rw [arcA1Coordinates30,arcB1Coordinates30]
    apply Prod.ext
    · simp [period30]; linear_combination hx
    · simp [period30]; linear_combination hy
  · rintro ⟨x,y⟩ ⟨h1,h2,h⟩
    obtain ⟨i,j,he⟩ := embedFlat_eq30.mp h
    have shift := onlyShift h1 h2 he
    rw [arcA1Coordinates30,arcB1Coordinates30] at he
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    rcases shift with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · apply unique
      refine ⟨h1,h2,?_,?_⟩
      · dsimp only; simp [period30] at ex; linear_combination ex
      · dsimp only; simp [period30] at ey; linear_combination ey
    · exfalso; apply excludeA1B1Shift130 x y h1.1 h1.2 h2.1 h2.2
      · simp [period30] at ex; linear_combination ex
      · simp [period30] at ey; linear_combination ey

theorem crossingA1B2Geometry30 :
    ∃! w : ℝ × ℝ, w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.2 ∈ Set.Icc (0:ℝ) 1 ∧
      embedFlat30 (flatArc30 0 0 w.1) = embedFlat30 (flatArc30 1 1 w.2) := by
  have onlyShift {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      {i j : ℤ} (he : flatArc30 0 0 x = flatArc30 1 1 y + period30 i j) :
      (i = -1 ∧ j = 0) := by
    obtain ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩ := arcA1Box30 hx
    obtain ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩ := arcB2Box30 hy
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    change (flatArc30 0 0 x).1 = (flatArc30 1 1 y).1 + 3*(i:ℝ)/2 at ex
    change (flatArc30 0 0 x).2 = (flatArc30 1 1 y).2 + ((i:ℝ)+2*(j:ℝ)) at ey
    have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [a0,b1,ex]
    have ihi : (i:ℝ) ≤ 2 := by linarith only [a1,b0,ex]
    have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [a2,b3,ey,ihi]
    have jhi : (j:ℝ) ≤ 3 := by linarith only [a3,b2,ey,ilo]
    have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
    have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
    have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
    have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
    have sx0 : (-23 / 10 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [ex,a0,b1]
    have sx1 : 3*(i:ℝ)/2 ≤ (-3 / 16 : ℝ) := by linarith only [ex,a1,b0]
    have sy0 : (-5 / 4 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [ey,a2,b3]
    have sy1 : (i:ℝ)+2*(j:ℝ) ≤ (7 / 8 : ℝ) := by linarith only [ey,a3,b2]
    interval_cases i <;> interval_cases j <;> norm_num at *
  obtain ⟨w,⟨h1,h2,hx,hy⟩,unique⟩ := crossingA1B2Equations30
  refine ⟨w,⟨h1,h2,?_⟩,?_⟩
  · apply embedFlat_eq30.mpr
    refine ⟨-1,0,?_⟩
    rw [arcA1Coordinates30,arcB2Coordinates30]
    apply Prod.ext
    · simp [period30]; linear_combination hx
    · simp [period30]; linear_combination hy
  · rintro ⟨x,y⟩ ⟨h1,h2,h⟩
    obtain ⟨i,j,he⟩ := embedFlat_eq30.mp h
    have shift := onlyShift h1 h2 he
    rw [arcA1Coordinates30,arcB2Coordinates30] at he
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    rcases shift with ⟨rfl,rfl⟩
    · apply unique
      refine ⟨h1,h2,?_,?_⟩
      · dsimp only; simp [period30] at ex; linear_combination ex
      · dsimp only; simp [period30] at ey; linear_combination ey

theorem crossingA1B3Geometry30 :
    ∃! w : ℝ × ℝ, w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.2 ∈ Set.Icc (0:ℝ) 1 ∧
      embedFlat30 (flatArc30 0 0 w.1) = embedFlat30 (flatArc30 1 2 w.2) := by
  have onlyShift {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      {i j : ℤ} (he : flatArc30 0 0 x = flatArc30 1 2 y + period30 i j) :
      (i = 0 ∧ j = 0) := by
    obtain ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩ := arcA1Box30 hx
    obtain ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩ := arcB3Box30 hy
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    change (flatArc30 0 0 x).1 = (flatArc30 1 2 y).1 + 3*(i:ℝ)/2 at ex
    change (flatArc30 0 0 x).2 = (flatArc30 1 2 y).2 + ((i:ℝ)+2*(j:ℝ)) at ey
    have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [a0,b1,ex]
    have ihi : (i:ℝ) ≤ 2 := by linarith only [a1,b0,ex]
    have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [a2,b3,ey,ihi]
    have jhi : (j:ℝ) ≤ 3 := by linarith only [a3,b2,ey,ilo]
    have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
    have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
    have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
    have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
    have sx0 : (-79 / 80 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [ex,a0,b1]
    have sx1 : 3*(i:ℝ)/2 ≤ (1 : ℝ) := by linarith only [ex,a1,b0]
    have sy0 : (-21 / 20 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [ey,a2,b3]
    have sy1 : (i:ℝ)+2*(j:ℝ) ≤ (1 : ℝ) := by linarith only [ey,a3,b2]
    interval_cases i <;> interval_cases j <;> norm_num at *
  obtain ⟨w,⟨h1,h2,hx,hy⟩,unique⟩ := crossingA1B3Equations30
  refine ⟨w,⟨h1,h2,?_⟩,?_⟩
  · apply embedFlat_eq30.mpr
    refine ⟨0,0,?_⟩
    rw [arcA1Coordinates30,arcB3Coordinates30]
    apply Prod.ext
    · simp [period30]; linear_combination hx
    · simp [period30]; linear_combination hy
  · rintro ⟨x,y⟩ ⟨h1,h2,h⟩
    obtain ⟨i,j,he⟩ := embedFlat_eq30.mp h
    have shift := onlyShift h1 h2 he
    rw [arcA1Coordinates30,arcB3Coordinates30] at he
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    rcases shift with ⟨rfl,rfl⟩
    · apply unique
      refine ⟨h1,h2,?_,?_⟩
      · dsimp only; simp [period30] at ex; linear_combination ex
      · dsimp only; simp [period30] at ey; linear_combination ey

theorem crossingA2A3Geometry30 :
    ∃! w : ℝ × ℝ, w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.2 ∈ Set.Icc (0:ℝ) 1 ∧
      embedFlat30 (flatArc30 0 1 w.1) = embedFlat30 (flatArc30 0 2 w.2) := by
  have onlyShift {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      {i j : ℤ} (he : flatArc30 0 1 x = flatArc30 0 2 y + period30 i j) :
      (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = -1) := by
    obtain ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩ := arcA2Box30 hx
    obtain ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩ := arcA3Box30 hy
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    change (flatArc30 0 1 x).1 = (flatArc30 0 2 y).1 + 3*(i:ℝ)/2 at ex
    change (flatArc30 0 1 x).2 = (flatArc30 0 2 y).2 + ((i:ℝ)+2*(j:ℝ)) at ey
    have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [a0,b1,ex]
    have ihi : (i:ℝ) ≤ 2 := by linarith only [a1,b0,ex]
    have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [a2,b3,ey,ihi]
    have jhi : (j:ℝ) ≤ 3 := by linarith only [a3,b2,ey,ilo]
    have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
    have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
    have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
    have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
    have sx0 : (-4 / 5 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [ex,a0,b1]
    have sx1 : 3*(i:ℝ)/2 ≤ (0 : ℝ) := by linarith only [ex,a1,b0]
    have sy0 : (-3 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [ey,a2,b3]
    have sy1 : (i:ℝ)+2*(j:ℝ) ≤ (0 : ℝ) := by linarith only [ey,a3,b2]
    interval_cases i <;> interval_cases j <;> norm_num at *
  obtain ⟨w,⟨h1,h2,hx,hy⟩,unique⟩ := crossingA2A3Equations30
  refine ⟨w,⟨h1,h2,?_⟩,?_⟩
  · apply embedFlat_eq30.mpr
    refine ⟨0,0,?_⟩
    rw [arcA2Coordinates30,arcA3Coordinates30]
    apply Prod.ext
    · simp [period30]; linear_combination hx
    · simp [period30]; linear_combination hy
  · rintro ⟨x,y⟩ ⟨h1,h2,h⟩
    obtain ⟨i,j,he⟩ := embedFlat_eq30.mp h
    have shift := onlyShift h1 h2 he
    rw [arcA2Coordinates30,arcA3Coordinates30] at he
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    rcases shift with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · apply unique
      refine ⟨h1,h2,?_,?_⟩
      · dsimp only; simp [period30] at ex; linear_combination ex
      · dsimp only; simp [period30] at ey; linear_combination ey
    · exfalso; apply excludeA2A3Shift130 x y h1.1 h1.2 h2.1 h2.2
      · simp [period30] at ex; linear_combination ex
      · simp [period30] at ey; linear_combination ey

theorem crossingA2B1Geometry30 :
    ∃! w : ℝ × ℝ, w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.2 ∈ Set.Icc (0:ℝ) 1 ∧
      embedFlat30 (flatArc30 0 1 w.1) = embedFlat30 (flatArc30 1 0 w.2) := by
  have onlyShift {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      {i j : ℤ} (he : flatArc30 0 1 x = flatArc30 1 0 y + period30 i j) :
      (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = -1) := by
    obtain ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩ := arcA2Box30 hx
    obtain ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩ := arcB1Box30 hy
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    change (flatArc30 0 1 x).1 = (flatArc30 1 0 y).1 + 3*(i:ℝ)/2 at ex
    change (flatArc30 0 1 x).2 = (flatArc30 1 0 y).2 + ((i:ℝ)+2*(j:ℝ)) at ey
    have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [a0,b1,ex]
    have ihi : (i:ℝ) ≤ 2 := by linarith only [a1,b0,ex]
    have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [a2,b3,ey,ihi]
    have jhi : (j:ℝ) ≤ 3 := by linarith only [a3,b2,ey,ilo]
    have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
    have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
    have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
    have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
    have sx0 : (-2 / 5 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [ex,a0,b1]
    have sx1 : 3*(i:ℝ)/2 ≤ (1 / 2 : ℝ) := by linarith only [ex,a1,b0]
    have sy0 : (-17 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [ey,a2,b3]
    have sy1 : (i:ℝ)+2*(j:ℝ) ≤ (3 / 4 : ℝ) := by linarith only [ey,a3,b2]
    interval_cases i <;> interval_cases j <;> norm_num at *
  obtain ⟨w,⟨h1,h2,hx,hy⟩,unique⟩ := crossingA2B1Equations30
  refine ⟨w,⟨h1,h2,?_⟩,?_⟩
  · apply embedFlat_eq30.mpr
    refine ⟨0,0,?_⟩
    rw [arcA2Coordinates30,arcB1Coordinates30]
    apply Prod.ext
    · simp [period30]; linear_combination hx
    · simp [period30]; linear_combination hy
  · rintro ⟨x,y⟩ ⟨h1,h2,h⟩
    obtain ⟨i,j,he⟩ := embedFlat_eq30.mp h
    have shift := onlyShift h1 h2 he
    rw [arcA2Coordinates30,arcB1Coordinates30] at he
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    rcases shift with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · apply unique
      refine ⟨h1,h2,?_,?_⟩
      · dsimp only; simp [period30] at ex; linear_combination ex
      · dsimp only; simp [period30] at ey; linear_combination ey
    · exfalso; apply excludeA2B1Shift130 x y h1.1 h1.2 h2.1 h2.2
      · simp [period30] at ex; linear_combination ex
      · simp [period30] at ey; linear_combination ey

theorem crossingA2B2Geometry30 :
    ∃! w : ℝ × ℝ, w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.2 ∈ Set.Icc (0:ℝ) 1 ∧
      embedFlat30 (flatArc30 0 1 w.1) = embedFlat30 (flatArc30 1 1 w.2) := by
  have onlyShift {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      {i j : ℤ} (he : flatArc30 0 1 x = flatArc30 1 1 y + period30 i j) :
      (i = -1 ∧ j = -1) ∨ (i = -1 ∧ j = 0) := by
    obtain ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩ := arcA2Box30 hx
    obtain ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩ := arcB2Box30 hy
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    change (flatArc30 0 1 x).1 = (flatArc30 1 1 y).1 + 3*(i:ℝ)/2 at ex
    change (flatArc30 0 1 x).2 = (flatArc30 1 1 y).2 + ((i:ℝ)+2*(j:ℝ)) at ey
    have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [a0,b1,ex]
    have ihi : (i:ℝ) ≤ 2 := by linarith only [a1,b0,ex]
    have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [a2,b3,ey,ihi]
    have jhi : (j:ℝ) ≤ 3 := by linarith only [a3,b2,ey,ilo]
    have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
    have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
    have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
    have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
    have sx0 : (-3 / 2 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [ex,a0,b1]
    have sx1 : 3*(i:ℝ)/2 ≤ (-3 / 16 : ℝ) := by linarith only [ex,a1,b0]
    have sy0 : (-3 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [ey,a2,b3]
    have sy1 : (i:ℝ)+2*(j:ℝ) ≤ (-3 / 8 : ℝ) := by linarith only [ey,a3,b2]
    interval_cases i <;> interval_cases j <;> norm_num at *
  obtain ⟨w,⟨h1,h2,hx,hy⟩,unique⟩ := crossingA2B2Equations30
  refine ⟨w,⟨h1,h2,?_⟩,?_⟩
  · apply embedFlat_eq30.mpr
    refine ⟨-1,-1,?_⟩
    rw [arcA2Coordinates30,arcB2Coordinates30]
    apply Prod.ext
    · simp [period30]; linear_combination hx
    · simp [period30]; linear_combination hy
  · rintro ⟨x,y⟩ ⟨h1,h2,h⟩
    obtain ⟨i,j,he⟩ := embedFlat_eq30.mp h
    have shift := onlyShift h1 h2 he
    rw [arcA2Coordinates30,arcB2Coordinates30] at he
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    rcases shift with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · apply unique
      refine ⟨h1,h2,?_,?_⟩
      · dsimp only; simp [period30] at ex; linear_combination ex
      · dsimp only; simp [period30] at ey; linear_combination ey
    · exfalso; apply excludeA2B2Shift130 x y h1.1 h1.2 h2.1 h2.2
      · simp [period30] at ex; linear_combination ex
      · simp [period30] at ey; linear_combination ey

theorem crossingA2B3Geometry30 :
    ∃! w : ℝ × ℝ, w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.2 ∈ Set.Icc (0:ℝ) 1 ∧
      embedFlat30 (flatArc30 0 1 w.1) = embedFlat30 (flatArc30 1 2 w.2) := by
  have onlyShift {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      {i j : ℤ} (he : flatArc30 0 1 x = flatArc30 1 2 y + period30 i j) :
      (i = 0 ∧ j = -1) := by
    obtain ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩ := arcA2Box30 hx
    obtain ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩ := arcB3Box30 hy
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    change (flatArc30 0 1 x).1 = (flatArc30 1 2 y).1 + 3*(i:ℝ)/2 at ex
    change (flatArc30 0 1 x).2 = (flatArc30 1 2 y).2 + ((i:ℝ)+2*(j:ℝ)) at ey
    have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [a0,b1,ex]
    have ihi : (i:ℝ) ≤ 2 := by linarith only [a1,b0,ex]
    have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [a2,b3,ey,ihi]
    have jhi : (j:ℝ) ≤ 3 := by linarith only [a3,b2,ey,ilo]
    have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
    have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
    have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
    have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
    have sx0 : (-3 / 16 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [ex,a0,b1]
    have sx1 : 3*(i:ℝ)/2 ≤ (1 : ℝ) := by linarith only [ex,a1,b0]
    have sy0 : (-14 / 5 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [ey,a2,b3]
    have sy1 : (i:ℝ)+2*(j:ℝ) ≤ (-1 / 4 : ℝ) := by linarith only [ey,a3,b2]
    interval_cases i <;> interval_cases j <;> norm_num at *
  obtain ⟨w,⟨h1,h2,hx,hy⟩,unique⟩ := crossingA2B3Equations30
  refine ⟨w,⟨h1,h2,?_⟩,?_⟩
  · apply embedFlat_eq30.mpr
    refine ⟨0,-1,?_⟩
    rw [arcA2Coordinates30,arcB3Coordinates30]
    apply Prod.ext
    · simp [period30]; linear_combination hx
    · simp [period30]; linear_combination hy
  · rintro ⟨x,y⟩ ⟨h1,h2,h⟩
    obtain ⟨i,j,he⟩ := embedFlat_eq30.mp h
    have shift := onlyShift h1 h2 he
    rw [arcA2Coordinates30,arcB3Coordinates30] at he
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    rcases shift with ⟨rfl,rfl⟩
    · apply unique
      refine ⟨h1,h2,?_,?_⟩
      · dsimp only; simp [period30] at ex; linear_combination ex
      · dsimp only; simp [period30] at ey; linear_combination ey

theorem crossingA3B1Geometry30 :
    ∃! w : ℝ × ℝ, w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.2 ∈ Set.Icc (0:ℝ) 1 ∧
      embedFlat30 (flatArc30 0 2 w.1) = embedFlat30 (flatArc30 1 0 w.2) := by
  have onlyShift {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      {i j : ℤ} (he : flatArc30 0 2 x = flatArc30 1 0 y + period30 i j) :
      (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by
    obtain ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩ := arcA3Box30 hx
    obtain ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩ := arcB1Box30 hy
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    change (flatArc30 0 2 x).1 = (flatArc30 1 0 y).1 + 3*(i:ℝ)/2 at ex
    change (flatArc30 0 2 x).2 = (flatArc30 1 0 y).2 + ((i:ℝ)+2*(j:ℝ)) at ey
    have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [a0,b1,ex]
    have ihi : (i:ℝ) ≤ 2 := by linarith only [a1,b0,ex]
    have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [a2,b3,ey,ihi]
    have jhi : (j:ℝ) ≤ 3 := by linarith only [a3,b2,ey,ilo]
    have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
    have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
    have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
    have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
    have sx0 : (-2 / 5 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [ex,a0,b1]
    have sx1 : 3*(i:ℝ)/2 ≤ (13 / 10 : ℝ) := by linarith only [ex,a1,b0]
    have sy0 : (-3 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [ey,a2,b3]
    have sy1 : (i:ℝ)+2*(j:ℝ) ≤ (2 : ℝ) := by linarith only [ey,a3,b2]
    interval_cases i <;> interval_cases j <;> norm_num at *
  obtain ⟨w,⟨h1,h2,hx,hy⟩,unique⟩ := crossingA3B1Equations30
  refine ⟨w,⟨h1,h2,?_⟩,?_⟩
  · apply embedFlat_eq30.mpr
    refine ⟨0,0,?_⟩
    rw [arcA3Coordinates30,arcB1Coordinates30]
    apply Prod.ext
    · simp [period30]; linear_combination hx
    · simp [period30]; linear_combination hy
  · rintro ⟨x,y⟩ ⟨h1,h2,h⟩
    obtain ⟨i,j,he⟩ := embedFlat_eq30.mp h
    have shift := onlyShift h1 h2 he
    rw [arcA3Coordinates30,arcB1Coordinates30] at he
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    rcases shift with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · apply unique
      refine ⟨h1,h2,?_,?_⟩
      · dsimp only; simp [period30] at ex; linear_combination ex
      · dsimp only; simp [period30] at ey; linear_combination ey
    · exfalso; apply excludeA3B1Shift130 x y h1.1 h1.2 h2.1 h2.2
      · simp [period30] at ex; linear_combination ex
      · simp [period30] at ey; linear_combination ey

theorem crossingA3B2Geometry30 :
    ∃! w : ℝ × ℝ, w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.2 ∈ Set.Icc (0:ℝ) 1 ∧
      embedFlat30 (flatArc30 0 2 w.1) = embedFlat30 (flatArc30 1 1 w.2) := by
  have onlyShift {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      {i j : ℤ} (he : flatArc30 0 2 x = flatArc30 1 1 y + period30 i j) :
      (i = 0 ∧ j = 0) ∨ (i = -1 ∧ j = 0) := by
    obtain ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩ := arcA3Box30 hx
    obtain ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩ := arcB2Box30 hy
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    change (flatArc30 0 2 x).1 = (flatArc30 1 1 y).1 + 3*(i:ℝ)/2 at ex
    change (flatArc30 0 2 x).2 = (flatArc30 1 1 y).2 + ((i:ℝ)+2*(j:ℝ)) at ey
    have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [a0,b1,ex]
    have ihi : (i:ℝ) ≤ 2 := by linarith only [a1,b0,ex]
    have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [a2,b3,ey,ihi]
    have jhi : (j:ℝ) ≤ 3 := by linarith only [a3,b2,ey,ilo]
    have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
    have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
    have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
    have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
    have sx0 : (-3 / 2 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [ex,a0,b1]
    have sx1 : 3*(i:ℝ)/2 ≤ (49 / 80 : ℝ) := by linarith only [ex,a1,b0]
    have sy0 : (-5 / 4 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [ey,a2,b3]
    have sy1 : (i:ℝ)+2*(j:ℝ) ≤ (7 / 8 : ℝ) := by linarith only [ey,a3,b2]
    interval_cases i <;> interval_cases j <;> norm_num at *
  obtain ⟨w,⟨h1,h2,hx,hy⟩,unique⟩ := crossingA3B2Equations30
  refine ⟨w,⟨h1,h2,?_⟩,?_⟩
  · apply embedFlat_eq30.mpr
    refine ⟨0,0,?_⟩
    rw [arcA3Coordinates30,arcB2Coordinates30]
    apply Prod.ext
    · simp [period30]; linear_combination hx
    · simp [period30]; linear_combination hy
  · rintro ⟨x,y⟩ ⟨h1,h2,h⟩
    obtain ⟨i,j,he⟩ := embedFlat_eq30.mp h
    have shift := onlyShift h1 h2 he
    rw [arcA3Coordinates30,arcB2Coordinates30] at he
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    rcases shift with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · apply unique
      refine ⟨h1,h2,?_,?_⟩
      · dsimp only; simp [period30] at ex; linear_combination ex
      · dsimp only; simp [period30] at ey; linear_combination ey
    · exfalso; apply excludeA3B2Shift130 x y h1.1 h1.2 h2.1 h2.2
      · simp [period30] at ex; linear_combination ex
      · simp [period30] at ey; linear_combination ey

theorem crossingA3B3Geometry30 :
    ∃! w : ℝ × ℝ, w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.2 ∈ Set.Icc (0:ℝ) 1 ∧
      embedFlat30 (flatArc30 0 2 w.1) = embedFlat30 (flatArc30 1 2 w.2) := by
  have onlyShift {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      {i j : ℤ} (he : flatArc30 0 2 x = flatArc30 1 2 y + period30 i j) :
      (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = -1) := by
    obtain ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩ := arcA3Box30 hx
    obtain ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩ := arcB3Box30 hy
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    change (flatArc30 0 2 x).1 = (flatArc30 1 2 y).1 + 3*(i:ℝ)/2 at ex
    change (flatArc30 0 2 x).2 = (flatArc30 1 2 y).2 + ((i:ℝ)+2*(j:ℝ)) at ey
    have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [a0,b1,ex]
    have ihi : (i:ℝ) ≤ 2 := by linarith only [a1,b0,ex]
    have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [a2,b3,ey,ihi]
    have jhi : (j:ℝ) ≤ 3 := by linarith only [a3,b2,ey,ilo]
    have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
    have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
    have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
    have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
    have sx0 : (-3 / 16 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [ex,a0,b1]
    have sx1 : 3*(i:ℝ)/2 ≤ (9 / 5 : ℝ) := by linarith only [ex,a1,b0]
    have sy0 : (-21 / 20 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [ey,a2,b3]
    have sy1 : (i:ℝ)+2*(j:ℝ) ≤ (1 : ℝ) := by linarith only [ey,a3,b2]
    interval_cases i <;> interval_cases j <;> norm_num at *
  obtain ⟨w,⟨h1,h2,hx,hy⟩,unique⟩ := crossingA3B3Equations30
  refine ⟨w,⟨h1,h2,?_⟩,?_⟩
  · apply embedFlat_eq30.mpr
    refine ⟨1,0,?_⟩
    rw [arcA3Coordinates30,arcB3Coordinates30]
    apply Prod.ext
    · simp [period30]; linear_combination hx
    · simp [period30]; linear_combination hy
  · rintro ⟨x,y⟩ ⟨h1,h2,h⟩
    obtain ⟨i,j,he⟩ := embedFlat_eq30.mp h
    have shift := onlyShift h1 h2 he
    rw [arcA3Coordinates30,arcB3Coordinates30] at he
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    rcases shift with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · apply unique
      refine ⟨h1,h2,?_,?_⟩
      · dsimp only; simp [period30] at ex; linear_combination ex
      · dsimp only; simp [period30] at ey; linear_combination ey
    · exfalso; apply excludeA3B3Shift130 x y h1.1 h1.2 h2.1 h2.2
      · simp [period30] at ex; linear_combination ex
      · simp [period30] at ey; linear_combination ey
    · exfalso; apply excludeA3B3Shift230 x y h1.1 h1.2 h2.1 h2.2
      · simp [period30] at ex; linear_combination ex
      · simp [period30] at ey; linear_combination ey

private theorem rotate_add30 (p q : Flat30) :
    rotate30 (p+q) = rotate30 p + rotate30 q := by
  ext <;> simp [rotate30] <;> ring

private theorem rotate_meet30 (p q : Flat30) :
    embedFlat30 (rotate30 p) = embedFlat30 (rotate30 q) ↔ embedFlat30 p = embedFlat30 q := by
  have forward (p q : Flat30) (h : embedFlat30 p = embedFlat30 q) :
      embedFlat30 (rotate30 p) = embedFlat30 (rotate30 q) := by
    obtain ⟨i,j,e⟩ := embedFlat_eq30.mp h
    apply embedFlat_eq30.mpr
    refine ⟨-i-j,i,?_⟩
    conv_lhs => rw [e]
    rw [rotate_add30, rotate_period30]
  constructor
  · intro h
    simpa only [rotate_order30] using forward _ _ (forward _ _ h)
  · exact forward _ _

def spin30 (i : Fin 3) : Fin 3 := ![1,2,0] i

theorem spinArc30 (a b : Fin 3) (t : ℝ) :
    flatArc30 (spin30 a) b t = rotate30 (flatArc30 a b t) := by
  fin_cases a <;> fin_cases b <;> apply Prod.ext <;>
    norm_num [flatArc30,spin30,controls30,curve30,rotate30,Prod.smul_fst,Prod.smul_snd] <;> ring

def pairMeets30 (a b c d : Fin 3) : Prop :=
  ∃! w : ℝ × ℝ, w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.2 ∈ Set.Icc (0:ℝ) 1 ∧
    embedFlat30 (flatArc30 a b w.1) = embedFlat30 (flatArc30 c d w.2)

theorem pairMeets_spin30 {a b c d : Fin 3} :
    pairMeets30 (spin30 a) b (spin30 c) d ↔ pairMeets30 a b c d := by
  unfold pairMeets30
  apply existsUnique_congr
  intro w
  rw [spinArc30,spinArc30,rotate_meet30]

theorem pairMeets_swap30 {a b c d : Fin 3} :
    pairMeets30 a b c d → pairMeets30 c d a b := by
  rintro ⟨w,⟨h1,h2,h⟩,unique⟩
  refine ⟨w.swap,⟨h2,h1,h.symm⟩,?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy,he⟩
  have e : (y,x)=w := unique (y,x) ⟨hy,hx,he.symm⟩
  exact congrArg Prod.swap e

theorem allPairsMeet30 (a b c d : Fin 3) (ne : (a,b) ≠ (c,d)) :
    pairMeets30 a b c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
  · exact (ne rfl).elim
  · exact crossingA1A2Geometry30
  · exact crossingA1A3Geometry30
  · exact crossingA1B1Geometry30
  · exact crossingA1B2Geometry30
  · exact crossingA1B3Geometry30
  · exact pairMeets_swap30 ((pairMeets_spin30 (a := 1) (b := 0) (c := 2) (d := 0)).mpr ((pairMeets_spin30 (a := 0) (b := 0) (c := 1) (d := 0)).mpr (crossingA1B1Geometry30)))
  · exact pairMeets_swap30 ((pairMeets_spin30 (a := 1) (b := 1) (c := 2) (d := 0)).mpr ((pairMeets_spin30 (a := 0) (b := 1) (c := 1) (d := 0)).mpr (crossingA2B1Geometry30)))
  · exact pairMeets_swap30 ((pairMeets_spin30 (a := 1) (b := 2) (c := 2) (d := 0)).mpr ((pairMeets_spin30 (a := 0) (b := 2) (c := 1) (d := 0)).mpr (crossingA3B1Geometry30)))
  · exact pairMeets_swap30 (crossingA1A2Geometry30)
  · exact (ne rfl).elim
  · exact crossingA2A3Geometry30
  · exact crossingA2B1Geometry30
  · exact crossingA2B2Geometry30
  · exact crossingA2B3Geometry30
  · exact pairMeets_swap30 ((pairMeets_spin30 (a := 1) (b := 0) (c := 2) (d := 1)).mpr ((pairMeets_spin30 (a := 0) (b := 0) (c := 1) (d := 1)).mpr (crossingA1B2Geometry30)))
  · exact pairMeets_swap30 ((pairMeets_spin30 (a := 1) (b := 1) (c := 2) (d := 1)).mpr ((pairMeets_spin30 (a := 0) (b := 1) (c := 1) (d := 1)).mpr (crossingA2B2Geometry30)))
  · exact pairMeets_swap30 ((pairMeets_spin30 (a := 1) (b := 2) (c := 2) (d := 1)).mpr ((pairMeets_spin30 (a := 0) (b := 2) (c := 1) (d := 1)).mpr (crossingA3B2Geometry30)))
  · exact pairMeets_swap30 (crossingA1A3Geometry30)
  · exact pairMeets_swap30 (crossingA2A3Geometry30)
  · exact (ne rfl).elim
  · exact crossingA3B1Geometry30
  · exact crossingA3B2Geometry30
  · exact crossingA3B3Geometry30
  · exact pairMeets_swap30 ((pairMeets_spin30 (a := 1) (b := 0) (c := 2) (d := 2)).mpr ((pairMeets_spin30 (a := 0) (b := 0) (c := 1) (d := 2)).mpr (crossingA1B3Geometry30)))
  · exact pairMeets_swap30 ((pairMeets_spin30 (a := 1) (b := 1) (c := 2) (d := 2)).mpr ((pairMeets_spin30 (a := 0) (b := 1) (c := 1) (d := 2)).mpr (crossingA2B3Geometry30)))
  · exact pairMeets_swap30 ((pairMeets_spin30 (a := 1) (b := 2) (c := 2) (d := 2)).mpr ((pairMeets_spin30 (a := 0) (b := 2) (c := 1) (d := 2)).mpr (crossingA3B3Geometry30)))
  · exact pairMeets_swap30 (crossingA1B1Geometry30)
  · exact pairMeets_swap30 (crossingA2B1Geometry30)
  · exact pairMeets_swap30 (crossingA3B1Geometry30)
  · exact (ne rfl).elim
  · exact (pairMeets_spin30 (a := 0) (b := 0) (c := 0) (d := 1)).mpr (crossingA1A2Geometry30)
  · exact (pairMeets_spin30 (a := 0) (b := 0) (c := 0) (d := 2)).mpr (crossingA1A3Geometry30)
  · exact (pairMeets_spin30 (a := 0) (b := 0) (c := 1) (d := 0)).mpr (crossingA1B1Geometry30)
  · exact (pairMeets_spin30 (a := 0) (b := 0) (c := 1) (d := 1)).mpr (crossingA1B2Geometry30)
  · exact (pairMeets_spin30 (a := 0) (b := 0) (c := 1) (d := 2)).mpr (crossingA1B3Geometry30)
  · exact pairMeets_swap30 (crossingA1B2Geometry30)
  · exact pairMeets_swap30 (crossingA2B2Geometry30)
  · exact pairMeets_swap30 (crossingA3B2Geometry30)
  · exact pairMeets_swap30 ((pairMeets_spin30 (a := 0) (b := 0) (c := 0) (d := 1)).mpr (crossingA1A2Geometry30))
  · exact (ne rfl).elim
  · exact (pairMeets_spin30 (a := 0) (b := 1) (c := 0) (d := 2)).mpr (crossingA2A3Geometry30)
  · exact (pairMeets_spin30 (a := 0) (b := 1) (c := 1) (d := 0)).mpr (crossingA2B1Geometry30)
  · exact (pairMeets_spin30 (a := 0) (b := 1) (c := 1) (d := 1)).mpr (crossingA2B2Geometry30)
  · exact (pairMeets_spin30 (a := 0) (b := 1) (c := 1) (d := 2)).mpr (crossingA2B3Geometry30)
  · exact pairMeets_swap30 (crossingA1B3Geometry30)
  · exact pairMeets_swap30 (crossingA2B3Geometry30)
  · exact pairMeets_swap30 (crossingA3B3Geometry30)
  · exact pairMeets_swap30 ((pairMeets_spin30 (a := 0) (b := 0) (c := 0) (d := 2)).mpr (crossingA1A3Geometry30))
  · exact pairMeets_swap30 ((pairMeets_spin30 (a := 0) (b := 1) (c := 0) (d := 2)).mpr (crossingA2A3Geometry30))
  · exact (ne rfl).elim
  · exact (pairMeets_spin30 (a := 0) (b := 2) (c := 1) (d := 0)).mpr (crossingA3B1Geometry30)
  · exact (pairMeets_spin30 (a := 0) (b := 2) (c := 1) (d := 1)).mpr (crossingA3B2Geometry30)
  · exact (pairMeets_spin30 (a := 0) (b := 2) (c := 1) (d := 2)).mpr (crossingA3B3Geometry30)
  · exact (pairMeets_spin30 (a := 1) (b := 0) (c := 2) (d := 0)).mpr ((pairMeets_spin30 (a := 0) (b := 0) (c := 1) (d := 0)).mpr (crossingA1B1Geometry30))
  · exact (pairMeets_spin30 (a := 1) (b := 0) (c := 2) (d := 1)).mpr ((pairMeets_spin30 (a := 0) (b := 0) (c := 1) (d := 1)).mpr (crossingA1B2Geometry30))
  · exact (pairMeets_spin30 (a := 1) (b := 0) (c := 2) (d := 2)).mpr ((pairMeets_spin30 (a := 0) (b := 0) (c := 1) (d := 2)).mpr (crossingA1B3Geometry30))
  · exact pairMeets_swap30 ((pairMeets_spin30 (a := 0) (b := 0) (c := 1) (d := 0)).mpr (crossingA1B1Geometry30))
  · exact pairMeets_swap30 ((pairMeets_spin30 (a := 0) (b := 1) (c := 1) (d := 0)).mpr (crossingA2B1Geometry30))
  · exact pairMeets_swap30 ((pairMeets_spin30 (a := 0) (b := 2) (c := 1) (d := 0)).mpr (crossingA3B1Geometry30))
  · exact (ne rfl).elim
  · exact (pairMeets_spin30 (a := 1) (b := 0) (c := 1) (d := 1)).mpr ((pairMeets_spin30 (a := 0) (b := 0) (c := 0) (d := 1)).mpr (crossingA1A2Geometry30))
  · exact (pairMeets_spin30 (a := 1) (b := 0) (c := 1) (d := 2)).mpr ((pairMeets_spin30 (a := 0) (b := 0) (c := 0) (d := 2)).mpr (crossingA1A3Geometry30))
  · exact (pairMeets_spin30 (a := 1) (b := 1) (c := 2) (d := 0)).mpr ((pairMeets_spin30 (a := 0) (b := 1) (c := 1) (d := 0)).mpr (crossingA2B1Geometry30))
  · exact (pairMeets_spin30 (a := 1) (b := 1) (c := 2) (d := 1)).mpr ((pairMeets_spin30 (a := 0) (b := 1) (c := 1) (d := 1)).mpr (crossingA2B2Geometry30))
  · exact (pairMeets_spin30 (a := 1) (b := 1) (c := 2) (d := 2)).mpr ((pairMeets_spin30 (a := 0) (b := 1) (c := 1) (d := 2)).mpr (crossingA2B3Geometry30))
  · exact pairMeets_swap30 ((pairMeets_spin30 (a := 0) (b := 0) (c := 1) (d := 1)).mpr (crossingA1B2Geometry30))
  · exact pairMeets_swap30 ((pairMeets_spin30 (a := 0) (b := 1) (c := 1) (d := 1)).mpr (crossingA2B2Geometry30))
  · exact pairMeets_swap30 ((pairMeets_spin30 (a := 0) (b := 2) (c := 1) (d := 1)).mpr (crossingA3B2Geometry30))
  · exact pairMeets_swap30 ((pairMeets_spin30 (a := 1) (b := 0) (c := 1) (d := 1)).mpr ((pairMeets_spin30 (a := 0) (b := 0) (c := 0) (d := 1)).mpr (crossingA1A2Geometry30)))
  · exact (ne rfl).elim
  · exact (pairMeets_spin30 (a := 1) (b := 1) (c := 1) (d := 2)).mpr ((pairMeets_spin30 (a := 0) (b := 1) (c := 0) (d := 2)).mpr (crossingA2A3Geometry30))
  · exact (pairMeets_spin30 (a := 1) (b := 2) (c := 2) (d := 0)).mpr ((pairMeets_spin30 (a := 0) (b := 2) (c := 1) (d := 0)).mpr (crossingA3B1Geometry30))
  · exact (pairMeets_spin30 (a := 1) (b := 2) (c := 2) (d := 1)).mpr ((pairMeets_spin30 (a := 0) (b := 2) (c := 1) (d := 1)).mpr (crossingA3B2Geometry30))
  · exact (pairMeets_spin30 (a := 1) (b := 2) (c := 2) (d := 2)).mpr ((pairMeets_spin30 (a := 0) (b := 2) (c := 1) (d := 2)).mpr (crossingA3B3Geometry30))
  · exact pairMeets_swap30 ((pairMeets_spin30 (a := 0) (b := 0) (c := 1) (d := 2)).mpr (crossingA1B3Geometry30))
  · exact pairMeets_swap30 ((pairMeets_spin30 (a := 0) (b := 1) (c := 1) (d := 2)).mpr (crossingA2B3Geometry30))
  · exact pairMeets_swap30 ((pairMeets_spin30 (a := 0) (b := 2) (c := 1) (d := 2)).mpr (crossingA3B3Geometry30))
  · exact pairMeets_swap30 ((pairMeets_spin30 (a := 1) (b := 0) (c := 1) (d := 2)).mpr ((pairMeets_spin30 (a := 0) (b := 0) (c := 0) (d := 2)).mpr (crossingA1A3Geometry30)))
  · exact pairMeets_swap30 ((pairMeets_spin30 (a := 1) (b := 1) (c := 1) (d := 2)).mpr ((pairMeets_spin30 (a := 0) (b := 1) (c := 0) (d := 2)).mpr (crossingA2A3Geometry30)))
  · exact (ne rfl).elim

theorem quadraticDeriv30 (a b c t : ℝ) :
    HasDerivAt (fun u => a*u^2+b*u+c) (2*a*t+b) t := by
  have h := hasDerivAt_id t
  have h1 := (((h.pow 2).const_mul a).add ((hasDerivAt_id t).const_mul b)).add_const c
  convert h1 using 1 <;> simp [pow_one,id] ; ring

theorem quadraticPairDeriv30 (a b c d e f t : ℝ) :
    deriv (fun u => (a*u^2+b*u+c,d*u^2+e*u+f)) t = (2*a*t+b,2*d*t+e) :=
  (HasDerivAt.prodMk (quadraticDeriv30 a b c t) (quadraticDeriv30 d e f t)).deriv

def wedge30 (v w : Flat30) : ℝ := v.1*w.2-v.2*w.1

theorem wedge_parallel30 (v w : Flat30) (r : ℝ) (h : v=r • w) : wedge30 v w=0 := by
  rw [h]
  simp [wedge30,Prod.smul_fst,Prod.smul_snd]
  ring

theorem arcA1Derivative30 (t : ℝ) : deriv (flatArc30 0 0) t =
    ((11 / 5 : ℝ) * t + (-8 / 5 : ℝ), (3 / 2 : ℝ) * t + (1 / 2 : ℝ)) := by
  rw [funext arcA1Coordinates30]
  convert quadraticPairDeriv30 (11 / 10 : ℝ) (-8 / 5 : ℝ) (0 : ℝ) (3 / 4 : ℝ) (1 / 2 : ℝ) (-1 / 4 : ℝ) t using 2 <;> ring

theorem arcA2Derivative30 (t : ℝ) : deriv (flatArc30 0 1) t =
    ((0 : ℝ), (-7 / 4 : ℝ)) := by
  rw [funext arcA2Coordinates30]
  convert quadraticPairDeriv30 (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (-7 / 4 : ℝ) (-1 / 4 : ℝ) t using 2 <;> ring

theorem arcA3Derivative30 (t : ℝ) : deriv (flatArc30 0 2) t =
    ((-11 / 5 : ℝ) * t + (8 / 5 : ℝ), (3 / 2 : ℝ) * t + (1 / 2 : ℝ)) := by
  rw [funext arcA3Coordinates30]
  convert quadraticPairDeriv30 (-11 / 10 : ℝ) (8 / 5 : ℝ) (0 : ℝ) (3 / 4 : ℝ) (1 / 2 : ℝ) (-1 / 4 : ℝ) t using 2 <;> ring

theorem arcB1Derivative30 (t : ℝ) : deriv (flatArc30 1 0) t =
    ((-89 / 40 : ℝ) * t + (17 / 40 : ℝ), (29 / 20 : ℝ) * t + (-37 / 20 : ℝ)) := by
  rw [funext arcB1Coordinates30]
  convert quadraticPairDeriv30 (-89 / 80 : ℝ) (17 / 40 : ℝ) (3 / 16 : ℝ) (29 / 40 : ℝ) (-37 / 20 : ℝ) (1 / 8 : ℝ) t using 2 <;> ring

theorem arcB2Derivative30 (t : ℝ) : deriv (flatArc30 1 1) t =
    ((21 / 16 : ℝ), (7 / 8 : ℝ)) := by
  rw [funext arcB2Coordinates30]
  convert quadraticPairDeriv30 (0 : ℝ) (21 / 16 : ℝ) (3 / 16 : ℝ) (0 : ℝ) (7 / 8 : ℝ) (1 / 8 : ℝ) t using 2 <;> ring

theorem arcB3Derivative30 (t : ℝ) : deriv (flatArc30 1 2) t =
    ((-1 / 40 : ℝ) * t + (-47 / 40 : ℝ), (-59 / 20 : ℝ) * t + (27 / 20 : ℝ)) := by
  rw [funext arcB3Coordinates30]
  convert quadraticPairDeriv30 (-1 / 80 : ℝ) (-47 / 40 : ℝ) (3 / 16 : ℝ) (-59 / 40 : ℝ) (27 / 20 : ℝ) (1 / 8 : ℝ) t using 2 <;> ring

theorem arcC1Derivative30 (t : ℝ) : deriv (flatArc30 2 0) t =
    ((1 / 40 : ℝ) * t + (47 / 40 : ℝ), (-59 / 20 : ℝ) * t + (27 / 20 : ℝ)) := by
  rw [funext arcC1Coordinates30]
  convert quadraticPairDeriv30 (1 / 80 : ℝ) (47 / 40 : ℝ) (-3 / 16 : ℝ) (-59 / 40 : ℝ) (27 / 20 : ℝ) (1 / 8 : ℝ) t using 2 <;> ring

theorem arcC2Derivative30 (t : ℝ) : deriv (flatArc30 2 1) t =
    ((-21 / 16 : ℝ), (7 / 8 : ℝ)) := by
  rw [funext arcC2Coordinates30]
  convert quadraticPairDeriv30 (0 : ℝ) (-21 / 16 : ℝ) (-3 / 16 : ℝ) (0 : ℝ) (7 / 8 : ℝ) (1 / 8 : ℝ) t using 2 <;> ring

theorem arcC3Derivative30 (t : ℝ) : deriv (flatArc30 2 2) t =
    ((89 / 40 : ℝ) * t + (-17 / 40 : ℝ), (29 / 20 : ℝ) * t + (-37 / 20 : ℝ)) := by
  rw [funext arcC3Coordinates30]
  convert quadraticPairDeriv30 (89 / 80 : ℝ) (-17 / 40 : ℝ) (-3 / 16 : ℝ) (29 / 40 : ℝ) (-37 / 20 : ℝ) (1 / 8 : ℝ) t using 2 <;> ring

theorem tangentsA1A230 {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (meet : embedFlat30 (flatArc30 0 0 x) = embedFlat30 (flatArc30 0 1 y)) :
    wedge30 (deriv (flatArc30 0 0) x) (deriv (flatArc30 0 1) y) ≠ 0 := by
  have onlyShift {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      {i j : ℤ} (he : flatArc30 0 0 x = flatArc30 0 1 y + period30 i j) :
      (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by
    obtain ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩ := arcA1Box30 hx
    obtain ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩ := arcA2Box30 hy
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    change (flatArc30 0 0 x).1 = (flatArc30 0 1 y).1 + 3*(i:ℝ)/2 at ex
    change (flatArc30 0 0 x).2 = (flatArc30 0 1 y).2 + ((i:ℝ)+2*(j:ℝ)) at ey
    have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [a0,b1,ex]
    have ihi : (i:ℝ) ≤ 2 := by linarith only [a1,b0,ex]
    have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [a2,b3,ey,ihi]
    have jhi : (j:ℝ) ≤ 3 := by linarith only [a3,b2,ey,ilo]
    have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
    have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
    have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
    have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
    have sx0 : (-4 / 5 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [ex,a0,b1]
    have sx1 : 3*(i:ℝ)/2 ≤ (0 : ℝ) := by linarith only [ex,a1,b0]
    have sy0 : (0 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [ey,a2,b3]
    have sy1 : (i:ℝ)+2*(j:ℝ) ≤ (3 : ℝ) := by linarith only [ey,a3,b2]
    interval_cases i <;> interval_cases j <;> norm_num at *
  intro hzero
  obtain ⟨i,j,he⟩ := embedFlat_eq30.mp meet
  have shift := onlyShift hx hy he
  rw [arcA1Coordinates30,arcA2Coordinates30] at he
  have ex := congrArg Prod.fst he
  have ey := congrArg Prod.snd he
  rcases shift with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hxEq : (11 / 10 : ℝ) * x^2 + (-8 / 5 : ℝ) * x^1 = 0 := by simp [period30] at ex; linear_combination ex
    have hyEq : (3 / 4 : ℝ) * x^2 + (1 / 2 : ℝ) * x^1 + (7 / 4 : ℝ) * y^1 = 0 := by simp [period30] at ey; linear_combination ey
    have other : y = (-3 / 7 : ℝ) * x^2 + (-2 / 7 : ℝ) * x := by linear_combination (4 / 7 : ℝ) * hyEq
    have hpoly : (-77 / 40 : ℝ) * x^2 + (14 / 5 : ℝ) * x^1 = 0 := by
      linear_combination (-7 / 4 : ℝ) * hxEq - (0 : ℝ) * hyEq

    have htang : (-77 / 20 : ℝ) * x^1 + (14 / 5 : ℝ) = 0 := by
      rw [arcA1Derivative30,arcA2Derivative30] at hzero
      simp only [wedge30] at hzero
      linear_combination hzero

    have impossible : (1:ℝ)=0 := by
      linear_combination ((55 / 56 : ℝ)) * hpoly + ((-55 / 112 : ℝ) * x + (5 / 14 : ℝ)) * htang
    norm_num at impossible
  · apply excludeA1A2Shift130 x y hx.1 hx.2 hy.1 hy.2
    · simp [period30] at ex; linear_combination ex
    · simp [period30] at ey; linear_combination ey

theorem tangentsA1A330 {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (meet : embedFlat30 (flatArc30 0 0 x) = embedFlat30 (flatArc30 0 2 y)) :
    wedge30 (deriv (flatArc30 0 0) x) (deriv (flatArc30 0 2) y) ≠ 0 := by
  have onlyShift {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      {i j : ℤ} (he : flatArc30 0 0 x = flatArc30 0 2 y + period30 i j) :
      (i = 0 ∧ j = 0) ∨ (i = -1 ∧ j = 0) ∨ (i = -1 ∧ j = 1) := by
    obtain ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩ := arcA1Box30 hx
    obtain ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩ := arcA3Box30 hy
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    change (flatArc30 0 0 x).1 = (flatArc30 0 2 y).1 + 3*(i:ℝ)/2 at ex
    change (flatArc30 0 0 x).2 = (flatArc30 0 2 y).2 + ((i:ℝ)+2*(j:ℝ)) at ey
    have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [a0,b1,ex]
    have ihi : (i:ℝ) ≤ 2 := by linarith only [a1,b0,ex]
    have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [a2,b3,ey,ihi]
    have jhi : (j:ℝ) ≤ 3 := by linarith only [a3,b2,ey,ilo]
    have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
    have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
    have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
    have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
    have sx0 : (-8 / 5 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [ex,a0,b1]
    have sx1 : 3*(i:ℝ)/2 ≤ (0 : ℝ) := by linarith only [ex,a1,b0]
    have sy0 : (-5 / 4 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [ey,a2,b3]
    have sy1 : (i:ℝ)+2*(j:ℝ) ≤ (5 / 4 : ℝ) := by linarith only [ey,a3,b2]
    interval_cases i <;> interval_cases j <;> norm_num at *
  intro hzero
  obtain ⟨i,j,he⟩ := embedFlat_eq30.mp meet
  have shift := onlyShift hx hy he
  rw [arcA1Coordinates30,arcA3Coordinates30] at he
  have ex := congrArg Prod.fst he
  have ey := congrArg Prod.snd he
  rcases shift with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hxEq : (11 / 10 : ℝ) * x^2 + (-8 / 5 : ℝ) * x^1 + (11 / 10 : ℝ) * y^2 + (-8 / 5 : ℝ) * y^1 = 0 := by simp [period30] at ex; linear_combination ex
    have hyEq : (3 / 4 : ℝ) * x^2 + (1 / 2 : ℝ) * x^1 + (-3 / 4 : ℝ) * y^2 + (-1 / 2 : ℝ) * y^1 = 0 := by simp [period30] at ey; linear_combination ey
    have other : y = (33 / 35 : ℝ) * x^2 + (-13 / 35 : ℝ) * x := by linear_combination (-3 / 7 : ℝ) * hxEq - (22 / 35 : ℝ) * hyEq
    have hpoly : (-13 / 20 : ℝ) * x^2 + (-8 / 5 : ℝ) * x^1 + (7 / 4 : ℝ) * y^2 = 0 := by
      linear_combination (1 / 2 : ℝ) * hxEq - (8 / 5 : ℝ) * hyEq
    try rw [other] at hpoly
    have htang : (33 / 5 : ℝ) * x^1 * y^1 + (-13 / 10 : ℝ) * x^1 + (-13 / 10 : ℝ) * y^1 + (-8 / 5 : ℝ) = 0 := by
      rw [arcA1Derivative30,arcA3Derivative30] at hzero
      simp only [wedge30] at hzero
      linear_combination hzero
    try rw [other] at htang
    have impossible : (1:ℝ)=0 := by
      linear_combination ((-2588553 / 779744 : ℝ) * x^2 + (3285711 / 1559488 : ℝ) * x + (437723 / 779744 : ℝ)) * hpoly + ((2588553 / 3118976 : ℝ) * x^3 + (-1076361 / 1559488 : ℝ) * x^2 + (-377663 / 1559488 : ℝ) * x + (-5 / 8 : ℝ)) * htang
    norm_num at impossible
  · apply excludeA1A3Shift130 x y hx.1 hx.2 hy.1 hy.2
    · simp [period30] at ex; linear_combination ex
    · simp [period30] at ey; linear_combination ey
  · apply excludeA1A3Shift230 x y hx.1 hx.2 hy.1 hy.2
    · simp [period30] at ex; linear_combination ex
    · simp [period30] at ey; linear_combination ey

theorem tangentsA1B130 {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (meet : embedFlat30 (flatArc30 0 0 x) = embedFlat30 (flatArc30 1 0 y)) :
    wedge30 (deriv (flatArc30 0 0) x) (deriv (flatArc30 1 0) y) ≠ 0 := by
  have onlyShift {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      {i j : ℤ} (he : flatArc30 0 0 x = flatArc30 1 0 y + period30 i j) :
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 0) := by
    obtain ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩ := arcA1Box30 hx
    obtain ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩ := arcB1Box30 hy
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    change (flatArc30 0 0 x).1 = (flatArc30 1 0 y).1 + 3*(i:ℝ)/2 at ex
    change (flatArc30 0 0 x).2 = (flatArc30 1 0 y).2 + ((i:ℝ)+2*(j:ℝ)) at ey
    have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [a0,b1,ex]
    have ihi : (i:ℝ) ≤ 2 := by linarith only [a1,b0,ex]
    have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [a2,b3,ey,ihi]
    have jhi : (j:ℝ) ≤ 3 := by linarith only [a3,b2,ey,ilo]
    have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
    have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
    have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
    have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
    have sx0 : (-6 / 5 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [ex,a0,b1]
    have sx1 : 3*(i:ℝ)/2 ≤ (1 / 2 : ℝ) := by linarith only [ex,a1,b0]
    have sy0 : (-3 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [ey,a2,b3]
    have sy1 : (i:ℝ)+2*(j:ℝ) ≤ (2 : ℝ) := by linarith only [ey,a3,b2]
    interval_cases i <;> interval_cases j <;> norm_num at *
  intro hzero
  obtain ⟨i,j,he⟩ := embedFlat_eq30.mp meet
  have shift := onlyShift hx hy he
  rw [arcA1Coordinates30,arcB1Coordinates30] at he
  have ex := congrArg Prod.fst he
  have ey := congrArg Prod.snd he
  rcases shift with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hxEq : (11 / 10 : ℝ) * x^2 + (-8 / 5 : ℝ) * x^1 + (89 / 80 : ℝ) * y^2 + (-17 / 40 : ℝ) * y^1 + (-3 / 16 : ℝ) = 0 := by simp [period30] at ex; linear_combination ex
    have hyEq : (3 / 4 : ℝ) * x^2 + (1 / 2 : ℝ) * x^1 + (-29 / 40 : ℝ) * y^2 + (37 / 20 : ℝ) * y^1 + (-19 / 8 : ℝ) = 0 := by simp [period30] at ey; linear_combination ey
    have other : y = (-373 / 400 : ℝ) * x^2 + (69 / 200 : ℝ) * x + (127 / 80 : ℝ) := by linear_combination (29 / 70 : ℝ) * hxEq - (-89 / 140 : ℝ) * hyEq
    have hpoly : (-1883 / 800 : ℝ) * x^2 + (1099 / 400 : ℝ) * x^1 + (-7 / 4 : ℝ) * y^2 + (217 / 160 : ℝ) = 0 := by
      linear_combination (-37 / 20 : ℝ) * hxEq - (17 / 40 : ℝ) * hyEq
    try rw [other] at hpoly
    have htang : (2611 / 400 : ℝ) * x^1 * y^1 + (-1883 / 400 : ℝ) * x^1 + (-483 / 400 : ℝ) * y^1 + (1099 / 400 : ℝ) = 0 := by
      rw [arcA1Derivative30,arcB1Derivative30] at hzero
      simp only [wedge30] at hzero
      linear_combination hzero
    try rw [other] at htang
    have impossible : (1:ℝ)=0 := by
      linear_combination ((98642461 / 135339008 : ℝ) * x^2 + (114823201 / 203008512 : ℝ) * x + (-13846879 / 58002432 : ℝ)) * hpoly + ((-98642461 / 541356032 : ℝ) * x^3 + (-174903803 / 1624068096 : ℝ) * x^2 + (424461691 / 1624068096 : ℝ) * x + (176574365 / 541356032 : ℝ)) * htang
    norm_num at impossible
  · apply excludeA1B1Shift130 x y hx.1 hx.2 hy.1 hy.2
    · simp [period30] at ex; linear_combination ex
    · simp [period30] at ey; linear_combination ey

theorem tangentsA1B230 {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (meet : embedFlat30 (flatArc30 0 0 x) = embedFlat30 (flatArc30 1 1 y)) :
    wedge30 (deriv (flatArc30 0 0) x) (deriv (flatArc30 1 1) y) ≠ 0 := by
  have onlyShift {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      {i j : ℤ} (he : flatArc30 0 0 x = flatArc30 1 1 y + period30 i j) :
      (i = -1 ∧ j = 0) := by
    obtain ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩ := arcA1Box30 hx
    obtain ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩ := arcB2Box30 hy
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    change (flatArc30 0 0 x).1 = (flatArc30 1 1 y).1 + 3*(i:ℝ)/2 at ex
    change (flatArc30 0 0 x).2 = (flatArc30 1 1 y).2 + ((i:ℝ)+2*(j:ℝ)) at ey
    have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [a0,b1,ex]
    have ihi : (i:ℝ) ≤ 2 := by linarith only [a1,b0,ex]
    have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [a2,b3,ey,ihi]
    have jhi : (j:ℝ) ≤ 3 := by linarith only [a3,b2,ey,ilo]
    have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
    have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
    have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
    have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
    have sx0 : (-23 / 10 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [ex,a0,b1]
    have sx1 : 3*(i:ℝ)/2 ≤ (-3 / 16 : ℝ) := by linarith only [ex,a1,b0]
    have sy0 : (-5 / 4 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [ey,a2,b3]
    have sy1 : (i:ℝ)+2*(j:ℝ) ≤ (7 / 8 : ℝ) := by linarith only [ey,a3,b2]
    interval_cases i <;> interval_cases j <;> norm_num at *
  intro hzero
  obtain ⟨i,j,he⟩ := embedFlat_eq30.mp meet
  have shift := onlyShift hx hy he
  rw [arcA1Coordinates30,arcB2Coordinates30] at he
  have ex := congrArg Prod.fst he
  have ey := congrArg Prod.snd he
  rcases shift with ⟨rfl,rfl⟩
  · have hxEq : (11 / 10 : ℝ) * x^2 + (-8 / 5 : ℝ) * x^1 + (-21 / 16 : ℝ) * y^1 + (21 / 16 : ℝ) = 0 := by simp [period30] at ex; linear_combination ex
    have hyEq : (3 / 4 : ℝ) * x^2 + (1 / 2 : ℝ) * x^1 + (-7 / 8 : ℝ) * y^1 + (5 / 8 : ℝ) = 0 := by simp [period30] at ey; linear_combination ey
    have other : y = (88 / 105 : ℝ) * x^2 + (-128 / 105 : ℝ) * x + (1 : ℝ) := by linear_combination (-16 / 21 : ℝ) * hxEq
    have hpoly : (-7 / 320 : ℝ) * x^2 + (-329 / 160 : ℝ) * x^1 + (21 / 64 : ℝ) = 0 := by
      linear_combination (7 / 8 : ℝ) * hxEq - (21 / 16 : ℝ) * hyEq

    have htang : (-7 / 160 : ℝ) * x^1 + (-329 / 160 : ℝ) = 0 := by
      rw [arcA1Derivative30,arcB2Derivative30] at hzero
      simp only [wedge30] at hzero
      linear_combination hzero

    have impossible : (1:ℝ)=0 := by
      linear_combination ((20 / 973 : ℝ)) * hpoly + ((-10 / 973 : ℝ) * x + (-470 / 973 : ℝ)) * htang
    norm_num at impossible

theorem tangentsA1B330 {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (meet : embedFlat30 (flatArc30 0 0 x) = embedFlat30 (flatArc30 1 2 y)) :
    wedge30 (deriv (flatArc30 0 0) x) (deriv (flatArc30 1 2) y) ≠ 0 := by
  have onlyShift {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      {i j : ℤ} (he : flatArc30 0 0 x = flatArc30 1 2 y + period30 i j) :
      (i = 0 ∧ j = 0) := by
    obtain ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩ := arcA1Box30 hx
    obtain ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩ := arcB3Box30 hy
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    change (flatArc30 0 0 x).1 = (flatArc30 1 2 y).1 + 3*(i:ℝ)/2 at ex
    change (flatArc30 0 0 x).2 = (flatArc30 1 2 y).2 + ((i:ℝ)+2*(j:ℝ)) at ey
    have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [a0,b1,ex]
    have ihi : (i:ℝ) ≤ 2 := by linarith only [a1,b0,ex]
    have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [a2,b3,ey,ihi]
    have jhi : (j:ℝ) ≤ 3 := by linarith only [a3,b2,ey,ilo]
    have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
    have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
    have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
    have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
    have sx0 : (-79 / 80 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [ex,a0,b1]
    have sx1 : 3*(i:ℝ)/2 ≤ (1 : ℝ) := by linarith only [ex,a1,b0]
    have sy0 : (-21 / 20 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [ey,a2,b3]
    have sy1 : (i:ℝ)+2*(j:ℝ) ≤ (1 : ℝ) := by linarith only [ey,a3,b2]
    interval_cases i <;> interval_cases j <;> norm_num at *
  intro hzero
  obtain ⟨i,j,he⟩ := embedFlat_eq30.mp meet
  have shift := onlyShift hx hy he
  rw [arcA1Coordinates30,arcB3Coordinates30] at he
  have ex := congrArg Prod.fst he
  have ey := congrArg Prod.snd he
  rcases shift with ⟨rfl,rfl⟩
  · have hxEq : (11 / 10 : ℝ) * x^2 + (-8 / 5 : ℝ) * x^1 + (1 / 80 : ℝ) * y^2 + (47 / 40 : ℝ) * y^1 + (-3 / 16 : ℝ) = 0 := by simp [period30] at ex; linear_combination ex
    have hyEq : (3 / 4 : ℝ) * x^2 + (1 / 2 : ℝ) * x^1 + (59 / 40 : ℝ) * y^2 + (-27 / 20 : ℝ) * y^1 + (-3 / 8 : ℝ) = 0 := by simp [period30] at ey; linear_combination ey
    have other : y = (-2581 / 2800 : ℝ) * x^2 + (1893 / 1400 : ℝ) * x + (87 / 560 : ℝ) := by linear_combination (59 / 70 : ℝ) * hxEq - (1 / 140 : ℝ) * hyEq
    have hpoly : (1893 / 800 : ℝ) * x^2 + (-629 / 400 : ℝ) * x^1 + (7 / 4 : ℝ) * y^2 + (-111 / 160 : ℝ) = 0 := by
      linear_combination (27 / 20 : ℝ) * hxEq - (-47 / 40 : ℝ) * hyEq
    try rw [other] at hpoly
    have htang : (-2581 / 400 : ℝ) * x^1 * y^1 + (1893 / 400 : ℝ) * x^1 + (1893 / 400 : ℝ) * y^1 + (-629 / 400 : ℝ) = 0 := by
      rw [arcA1Derivative30,arcB3Derivative30] at hzero
      simp only [wedge30] at hzero
      linear_combination hzero
    try rw [other] at htang
    have impossible : (1:ℝ)=0 := by
      linear_combination ((-7227334267 / 3086818896 : ℝ) * x^2 + (1913834017 / 514469816 : ℝ) * x + (-53074550229 / 29839249328 : ℝ)) * hpoly + ((7227334267 / 12347275584 : ℝ) * x^3 + (-5594598651 / 4115758528 : ℝ) * x^2 + (140719698423 / 119356997312 : ℝ) * x + (22642438355 / 119356997312 : ℝ)) * htang
    norm_num at impossible

theorem tangentsA2A330 {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (meet : embedFlat30 (flatArc30 0 1 x) = embedFlat30 (flatArc30 0 2 y)) :
    wedge30 (deriv (flatArc30 0 1) x) (deriv (flatArc30 0 2) y) ≠ 0 := by
  have onlyShift {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      {i j : ℤ} (he : flatArc30 0 1 x = flatArc30 0 2 y + period30 i j) :
      (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = -1) := by
    obtain ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩ := arcA2Box30 hx
    obtain ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩ := arcA3Box30 hy
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    change (flatArc30 0 1 x).1 = (flatArc30 0 2 y).1 + 3*(i:ℝ)/2 at ex
    change (flatArc30 0 1 x).2 = (flatArc30 0 2 y).2 + ((i:ℝ)+2*(j:ℝ)) at ey
    have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [a0,b1,ex]
    have ihi : (i:ℝ) ≤ 2 := by linarith only [a1,b0,ex]
    have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [a2,b3,ey,ihi]
    have jhi : (j:ℝ) ≤ 3 := by linarith only [a3,b2,ey,ilo]
    have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
    have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
    have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
    have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
    have sx0 : (-4 / 5 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [ex,a0,b1]
    have sx1 : 3*(i:ℝ)/2 ≤ (0 : ℝ) := by linarith only [ex,a1,b0]
    have sy0 : (-3 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [ey,a2,b3]
    have sy1 : (i:ℝ)+2*(j:ℝ) ≤ (0 : ℝ) := by linarith only [ey,a3,b2]
    interval_cases i <;> interval_cases j <;> norm_num at *
  intro hzero
  obtain ⟨i,j,he⟩ := embedFlat_eq30.mp meet
  have shift := onlyShift hx hy he
  rw [arcA2Coordinates30,arcA3Coordinates30] at he
  have ex := congrArg Prod.fst he
  have ey := congrArg Prod.snd he
  rcases shift with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hxEq : (11 / 10 : ℝ) * y^2 + (-8 / 5 : ℝ) * y^1 = 0 := by simp [period30] at ex; linear_combination ex
    have hyEq : (-7 / 4 : ℝ) * x^1 + (-3 / 4 : ℝ) * y^2 + (-1 / 2 : ℝ) * y^1 = 0 := by simp [period30] at ey; linear_combination ey
    have other : y = (-11 / 10 : ℝ) * x := by linear_combination (-3 / 7 : ℝ) * hxEq - (22 / 35 : ℝ) * hyEq
    have hpoly : (14 / 5 : ℝ) * x^1 + (7 / 4 : ℝ) * y^2 = 0 := by
      linear_combination (1 / 2 : ℝ) * hxEq - (8 / 5 : ℝ) * hyEq
    try rw [other] at hpoly
    have htang : (-77 / 20 : ℝ) * y^1 + (14 / 5 : ℝ) = 0 := by
      rw [arcA2Derivative30,arcA3Derivative30] at hzero
      simp only [wedge30] at hzero
      linear_combination hzero
    try rw [other] at htang
    have impossible : (1:ℝ)=0 := by
      linear_combination ((-121 / 112 : ℝ)) * hpoly + ((121 / 224 : ℝ) * x + (5 / 14 : ℝ)) * htang
    norm_num at impossible
  · apply excludeA2A3Shift130 x y hx.1 hx.2 hy.1 hy.2
    · simp [period30] at ex; linear_combination ex
    · simp [period30] at ey; linear_combination ey

theorem tangentsA2B130 {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (meet : embedFlat30 (flatArc30 0 1 x) = embedFlat30 (flatArc30 1 0 y)) :
    wedge30 (deriv (flatArc30 0 1) x) (deriv (flatArc30 1 0) y) ≠ 0 := by
  have onlyShift {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      {i j : ℤ} (he : flatArc30 0 1 x = flatArc30 1 0 y + period30 i j) :
      (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = -1) := by
    obtain ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩ := arcA2Box30 hx
    obtain ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩ := arcB1Box30 hy
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    change (flatArc30 0 1 x).1 = (flatArc30 1 0 y).1 + 3*(i:ℝ)/2 at ex
    change (flatArc30 0 1 x).2 = (flatArc30 1 0 y).2 + ((i:ℝ)+2*(j:ℝ)) at ey
    have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [a0,b1,ex]
    have ihi : (i:ℝ) ≤ 2 := by linarith only [a1,b0,ex]
    have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [a2,b3,ey,ihi]
    have jhi : (j:ℝ) ≤ 3 := by linarith only [a3,b2,ey,ilo]
    have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
    have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
    have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
    have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
    have sx0 : (-2 / 5 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [ex,a0,b1]
    have sx1 : 3*(i:ℝ)/2 ≤ (1 / 2 : ℝ) := by linarith only [ex,a1,b0]
    have sy0 : (-17 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [ey,a2,b3]
    have sy1 : (i:ℝ)+2*(j:ℝ) ≤ (3 / 4 : ℝ) := by linarith only [ey,a3,b2]
    interval_cases i <;> interval_cases j <;> norm_num at *
  intro hzero
  obtain ⟨i,j,he⟩ := embedFlat_eq30.mp meet
  have shift := onlyShift hx hy he
  rw [arcA2Coordinates30,arcB1Coordinates30] at he
  have ex := congrArg Prod.fst he
  have ey := congrArg Prod.snd he
  rcases shift with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hxEq : (89 / 80 : ℝ) * y^2 + (-17 / 40 : ℝ) * y^1 + (-3 / 16 : ℝ) = 0 := by simp [period30] at ex; linear_combination ex
    have hyEq : (-7 / 4 : ℝ) * x^1 + (-29 / 40 : ℝ) * y^2 + (37 / 20 : ℝ) * y^1 + (-3 / 8 : ℝ) = 0 := by simp [period30] at ey; linear_combination ey
    have other : y = (89 / 80 : ℝ) * x + (177 / 560 : ℝ) := by linear_combination (29 / 70 : ℝ) * hxEq - (-89 / 140 : ℝ) * hyEq
    have hpoly : (119 / 160 : ℝ) * x^1 + (-7 / 4 : ℝ) * y^2 + (81 / 160 : ℝ) = 0 := by
      linear_combination (-37 / 20 : ℝ) * hxEq - (17 / 40 : ℝ) * hyEq
    try rw [other] at hpoly
    have htang : (-623 / 160 : ℝ) * y^1 + (119 / 160 : ℝ) = 0 := by
      rw [arcA2Derivative30,arcB1Derivative30] at hzero
      simp only [wedge30] at hzero
      linear_combination hzero
    try rw [other] at htang
    have impossible : (1:ℝ)=0 := by
      linear_combination ((7921 / 2842 : ℝ)) * hpoly + ((-7921 / 5684 : ℝ) * x + (-6233 / 39788 : ℝ)) * htang
    norm_num at impossible
  · apply excludeA2B1Shift130 x y hx.1 hx.2 hy.1 hy.2
    · simp [period30] at ex; linear_combination ex
    · simp [period30] at ey; linear_combination ey

theorem tangentsA2B230 {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (meet : embedFlat30 (flatArc30 0 1 x) = embedFlat30 (flatArc30 1 1 y)) :
    wedge30 (deriv (flatArc30 0 1) x) (deriv (flatArc30 1 1) y) ≠ 0 := by
  have onlyShift {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      {i j : ℤ} (he : flatArc30 0 1 x = flatArc30 1 1 y + period30 i j) :
      (i = -1 ∧ j = -1) ∨ (i = -1 ∧ j = 0) := by
    obtain ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩ := arcA2Box30 hx
    obtain ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩ := arcB2Box30 hy
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    change (flatArc30 0 1 x).1 = (flatArc30 1 1 y).1 + 3*(i:ℝ)/2 at ex
    change (flatArc30 0 1 x).2 = (flatArc30 1 1 y).2 + ((i:ℝ)+2*(j:ℝ)) at ey
    have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [a0,b1,ex]
    have ihi : (i:ℝ) ≤ 2 := by linarith only [a1,b0,ex]
    have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [a2,b3,ey,ihi]
    have jhi : (j:ℝ) ≤ 3 := by linarith only [a3,b2,ey,ilo]
    have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
    have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
    have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
    have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
    have sx0 : (-3 / 2 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [ex,a0,b1]
    have sx1 : 3*(i:ℝ)/2 ≤ (-3 / 16 : ℝ) := by linarith only [ex,a1,b0]
    have sy0 : (-3 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [ey,a2,b3]
    have sy1 : (i:ℝ)+2*(j:ℝ) ≤ (-3 / 8 : ℝ) := by linarith only [ey,a3,b2]
    interval_cases i <;> interval_cases j <;> norm_num at *
  intro hzero
  obtain ⟨i,j,he⟩ := embedFlat_eq30.mp meet
  have shift := onlyShift hx hy he
  rw [arcA2Coordinates30,arcB2Coordinates30] at he
  have ex := congrArg Prod.fst he
  have ey := congrArg Prod.snd he
  rcases shift with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hxEq : (-21 / 16 : ℝ) * y^1 + (21 / 16 : ℝ) = 0 := by simp [period30] at ex; linear_combination ex
    have hyEq : (-7 / 4 : ℝ) * x^1 + (-7 / 8 : ℝ) * y^1 + (21 / 8 : ℝ) = 0 := by simp [period30] at ey; linear_combination ey
    have other : y = (1 : ℝ) := by linear_combination (-16 / 21 : ℝ) * hxEq
    have hpoly : (147 / 64 : ℝ) * x^1 + (-147 / 64 : ℝ) = 0 := by
      linear_combination (7 / 8 : ℝ) * hxEq - (21 / 16 : ℝ) * hyEq

    have htang : (147 / 64 : ℝ) = 0 := by
      rw [arcA2Derivative30,arcB2Derivative30] at hzero
      simp only [wedge30] at hzero
      linear_combination hzero

    have impossible : (1:ℝ)=0 := by
      linear_combination ((0 : ℝ)) * hpoly + ((64 / 147 : ℝ)) * htang
    norm_num at impossible
  · apply excludeA2B2Shift130 x y hx.1 hx.2 hy.1 hy.2
    · simp [period30] at ex; linear_combination ex
    · simp [period30] at ey; linear_combination ey

theorem tangentsA2B330 {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (meet : embedFlat30 (flatArc30 0 1 x) = embedFlat30 (flatArc30 1 2 y)) :
    wedge30 (deriv (flatArc30 0 1) x) (deriv (flatArc30 1 2) y) ≠ 0 := by
  have onlyShift {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      {i j : ℤ} (he : flatArc30 0 1 x = flatArc30 1 2 y + period30 i j) :
      (i = 0 ∧ j = -1) := by
    obtain ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩ := arcA2Box30 hx
    obtain ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩ := arcB3Box30 hy
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    change (flatArc30 0 1 x).1 = (flatArc30 1 2 y).1 + 3*(i:ℝ)/2 at ex
    change (flatArc30 0 1 x).2 = (flatArc30 1 2 y).2 + ((i:ℝ)+2*(j:ℝ)) at ey
    have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [a0,b1,ex]
    have ihi : (i:ℝ) ≤ 2 := by linarith only [a1,b0,ex]
    have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [a2,b3,ey,ihi]
    have jhi : (j:ℝ) ≤ 3 := by linarith only [a3,b2,ey,ilo]
    have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
    have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
    have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
    have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
    have sx0 : (-3 / 16 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [ex,a0,b1]
    have sx1 : 3*(i:ℝ)/2 ≤ (1 : ℝ) := by linarith only [ex,a1,b0]
    have sy0 : (-14 / 5 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [ey,a2,b3]
    have sy1 : (i:ℝ)+2*(j:ℝ) ≤ (-1 / 4 : ℝ) := by linarith only [ey,a3,b2]
    interval_cases i <;> interval_cases j <;> norm_num at *
  intro hzero
  obtain ⟨i,j,he⟩ := embedFlat_eq30.mp meet
  have shift := onlyShift hx hy he
  rw [arcA2Coordinates30,arcB3Coordinates30] at he
  have ex := congrArg Prod.fst he
  have ey := congrArg Prod.snd he
  rcases shift with ⟨rfl,rfl⟩
  · have hxEq : (1 / 80 : ℝ) * y^2 + (47 / 40 : ℝ) * y^1 + (-3 / 16 : ℝ) = 0 := by simp [period30] at ex; linear_combination ex
    have hyEq : (-7 / 4 : ℝ) * x^1 + (59 / 40 : ℝ) * y^2 + (-27 / 20 : ℝ) * y^1 + (13 / 8 : ℝ) = 0 := by simp [period30] at ey; linear_combination ey
    have other : y = (-1 / 80 : ℝ) * x + (19 / 112 : ℝ) := by linear_combination (59 / 70 : ℝ) * hxEq - (1 / 140 : ℝ) * hyEq
    have hpoly : (-329 / 160 : ℝ) * x^1 + (7 / 4 : ℝ) * y^2 + (53 / 32 : ℝ) = 0 := by
      linear_combination (27 / 20 : ℝ) * hxEq - (-47 / 40 : ℝ) * hyEq
    try rw [other] at hpoly
    have htang : (-7 / 160 : ℝ) * y^1 + (-329 / 160 : ℝ) = 0 := by
      rw [arcA2Derivative30,arcB3Derivative30] at hzero
      simp only [wedge30] at hzero
      linear_combination hzero
    try rw [other] at htang
    have impossible : (1:ℝ)=0 := by
      linear_combination ((-1 / 3892 : ℝ)) * hpoly + ((1 / 7784 : ℝ) * x + (-26415 / 54488 : ℝ)) * htang
    norm_num at impossible

theorem tangentsA3B130 {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (meet : embedFlat30 (flatArc30 0 2 x) = embedFlat30 (flatArc30 1 0 y)) :
    wedge30 (deriv (flatArc30 0 2) x) (deriv (flatArc30 1 0) y) ≠ 0 := by
  have onlyShift {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      {i j : ℤ} (he : flatArc30 0 2 x = flatArc30 1 0 y + period30 i j) :
      (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by
    obtain ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩ := arcA3Box30 hx
    obtain ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩ := arcB1Box30 hy
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    change (flatArc30 0 2 x).1 = (flatArc30 1 0 y).1 + 3*(i:ℝ)/2 at ex
    change (flatArc30 0 2 x).2 = (flatArc30 1 0 y).2 + ((i:ℝ)+2*(j:ℝ)) at ey
    have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [a0,b1,ex]
    have ihi : (i:ℝ) ≤ 2 := by linarith only [a1,b0,ex]
    have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [a2,b3,ey,ihi]
    have jhi : (j:ℝ) ≤ 3 := by linarith only [a3,b2,ey,ilo]
    have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
    have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
    have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
    have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
    have sx0 : (-2 / 5 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [ex,a0,b1]
    have sx1 : 3*(i:ℝ)/2 ≤ (13 / 10 : ℝ) := by linarith only [ex,a1,b0]
    have sy0 : (-3 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [ey,a2,b3]
    have sy1 : (i:ℝ)+2*(j:ℝ) ≤ (2 : ℝ) := by linarith only [ey,a3,b2]
    interval_cases i <;> interval_cases j <;> norm_num at *
  intro hzero
  obtain ⟨i,j,he⟩ := embedFlat_eq30.mp meet
  have shift := onlyShift hx hy he
  rw [arcA3Coordinates30,arcB1Coordinates30] at he
  have ex := congrArg Prod.fst he
  have ey := congrArg Prod.snd he
  rcases shift with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hxEq : (-11 / 10 : ℝ) * x^2 + (8 / 5 : ℝ) * x^1 + (89 / 80 : ℝ) * y^2 + (-17 / 40 : ℝ) * y^1 + (-3 / 16 : ℝ) = 0 := by simp [period30] at ex; linear_combination ex
    have hyEq : (3 / 4 : ℝ) * x^2 + (1 / 2 : ℝ) * x^1 + (-29 / 40 : ℝ) * y^2 + (37 / 20 : ℝ) * y^1 + (-3 / 8 : ℝ) = 0 := by simp [period30] at ey; linear_combination ey
    have other : y = (-59 / 2800 : ℝ) * x^2 + (-1373 / 1400 : ℝ) * x + (177 / 560 : ℝ) := by linear_combination (29 / 70 : ℝ) * hxEq - (-89 / 140 : ℝ) * hyEq
    have hpoly : (1373 / 800 : ℝ) * x^2 + (-1269 / 400 : ℝ) * x^1 + (-7 / 4 : ℝ) * y^2 + (81 / 160 : ℝ) = 0 := by
      linear_combination (-37 / 20 : ℝ) * hxEq - (17 / 40 : ℝ) * hyEq
    try rw [other] at hpoly
    have htang : (59 / 400 : ℝ) * x^1 * y^1 + (1373 / 400 : ℝ) * x^1 + (1373 / 400 : ℝ) * y^1 + (-1269 / 400 : ℝ) = 0 := by
      rw [arcA3Derivative30,arcB1Derivative30] at hzero
      simp only [wedge30] at hzero
      linear_combination hzero
    try rw [other] at htang
    have impossible : (1:ℝ)=0 := by
      linear_combination ((845719393 / 782798084544 : ℝ) * x^2 + (29630311471 / 391399042272 : ℝ) * x + (-23284260863 / 782798084544 : ℝ)) * hpoly + ((-845719393 / 3131192338176 : ℝ) * x^3 + (-26313838871 / 1043730779392 : ℝ) * x^2 + (2329109801 / 149104397056 : ℝ) * x + (-1514697780535 / 3131192338176 : ℝ)) * htang
    norm_num at impossible
  · apply excludeA3B1Shift130 x y hx.1 hx.2 hy.1 hy.2
    · simp [period30] at ex; linear_combination ex
    · simp [period30] at ey; linear_combination ey

theorem tangentsA3B230 {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (meet : embedFlat30 (flatArc30 0 2 x) = embedFlat30 (flatArc30 1 1 y)) :
    wedge30 (deriv (flatArc30 0 2) x) (deriv (flatArc30 1 1) y) ≠ 0 := by
  have onlyShift {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      {i j : ℤ} (he : flatArc30 0 2 x = flatArc30 1 1 y + period30 i j) :
      (i = 0 ∧ j = 0) ∨ (i = -1 ∧ j = 0) := by
    obtain ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩ := arcA3Box30 hx
    obtain ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩ := arcB2Box30 hy
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    change (flatArc30 0 2 x).1 = (flatArc30 1 1 y).1 + 3*(i:ℝ)/2 at ex
    change (flatArc30 0 2 x).2 = (flatArc30 1 1 y).2 + ((i:ℝ)+2*(j:ℝ)) at ey
    have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [a0,b1,ex]
    have ihi : (i:ℝ) ≤ 2 := by linarith only [a1,b0,ex]
    have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [a2,b3,ey,ihi]
    have jhi : (j:ℝ) ≤ 3 := by linarith only [a3,b2,ey,ilo]
    have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
    have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
    have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
    have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
    have sx0 : (-3 / 2 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [ex,a0,b1]
    have sx1 : 3*(i:ℝ)/2 ≤ (49 / 80 : ℝ) := by linarith only [ex,a1,b0]
    have sy0 : (-5 / 4 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [ey,a2,b3]
    have sy1 : (i:ℝ)+2*(j:ℝ) ≤ (7 / 8 : ℝ) := by linarith only [ey,a3,b2]
    interval_cases i <;> interval_cases j <;> norm_num at *
  intro hzero
  obtain ⟨i,j,he⟩ := embedFlat_eq30.mp meet
  have shift := onlyShift hx hy he
  rw [arcA3Coordinates30,arcB2Coordinates30] at he
  have ex := congrArg Prod.fst he
  have ey := congrArg Prod.snd he
  rcases shift with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hxEq : (-11 / 10 : ℝ) * x^2 + (8 / 5 : ℝ) * x^1 + (-21 / 16 : ℝ) * y^1 + (-3 / 16 : ℝ) = 0 := by simp [period30] at ex; linear_combination ex
    have hyEq : (3 / 4 : ℝ) * x^2 + (1 / 2 : ℝ) * x^1 + (-7 / 8 : ℝ) * y^1 + (-3 / 8 : ℝ) = 0 := by simp [period30] at ey; linear_combination ey
    have other : y = (-88 / 105 : ℝ) * x^2 + (128 / 105 : ℝ) * x + (-1 / 7 : ℝ) := by linear_combination (-16 / 21 : ℝ) * hxEq
    have hpoly : (-623 / 320 : ℝ) * x^2 + (119 / 160 : ℝ) * x^1 + (21 / 64 : ℝ) = 0 := by
      linear_combination (7 / 8 : ℝ) * hxEq - (21 / 16 : ℝ) * hyEq

    have htang : (-623 / 160 : ℝ) * x^1 + (119 / 160 : ℝ) = 0 := by
      rw [arcA3Derivative30,arcB2Derivative30] at hzero
      simp only [wedge30] at hzero
      linear_combination hzero

    have impossible : (1:ℝ)=0 := by
      linear_combination ((3560 / 1421 : ℝ)) * hpoly + ((-1780 / 1421 : ℝ) * x + (340 / 1421 : ℝ)) * htang
    norm_num at impossible
  · apply excludeA3B2Shift130 x y hx.1 hx.2 hy.1 hy.2
    · simp [period30] at ex; linear_combination ex
    · simp [period30] at ey; linear_combination ey

theorem tangentsA3B330 {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (meet : embedFlat30 (flatArc30 0 2 x) = embedFlat30 (flatArc30 1 2 y)) :
    wedge30 (deriv (flatArc30 0 2) x) (deriv (flatArc30 1 2) y) ≠ 0 := by
  have onlyShift {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      {i j : ℤ} (he : flatArc30 0 2 x = flatArc30 1 2 y + period30 i j) :
      (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = -1) := by
    obtain ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩ := arcA3Box30 hx
    obtain ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩ := arcB3Box30 hy
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    change (flatArc30 0 2 x).1 = (flatArc30 1 2 y).1 + 3*(i:ℝ)/2 at ex
    change (flatArc30 0 2 x).2 = (flatArc30 1 2 y).2 + ((i:ℝ)+2*(j:ℝ)) at ey
    have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [a0,b1,ex]
    have ihi : (i:ℝ) ≤ 2 := by linarith only [a1,b0,ex]
    have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [a2,b3,ey,ihi]
    have jhi : (j:ℝ) ≤ 3 := by linarith only [a3,b2,ey,ilo]
    have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
    have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
    have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
    have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
    have sx0 : (-3 / 16 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [ex,a0,b1]
    have sx1 : 3*(i:ℝ)/2 ≤ (9 / 5 : ℝ) := by linarith only [ex,a1,b0]
    have sy0 : (-21 / 20 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [ey,a2,b3]
    have sy1 : (i:ℝ)+2*(j:ℝ) ≤ (1 : ℝ) := by linarith only [ey,a3,b2]
    interval_cases i <;> interval_cases j <;> norm_num at *
  intro hzero
  obtain ⟨i,j,he⟩ := embedFlat_eq30.mp meet
  have shift := onlyShift hx hy he
  rw [arcA3Coordinates30,arcB3Coordinates30] at he
  have ex := congrArg Prod.fst he
  have ey := congrArg Prod.snd he
  rcases shift with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hxEq : (-11 / 10 : ℝ) * x^2 + (8 / 5 : ℝ) * x^1 + (1 / 80 : ℝ) * y^2 + (47 / 40 : ℝ) * y^1 + (-27 / 16 : ℝ) = 0 := by simp [period30] at ex; linear_combination ex
    have hyEq : (3 / 4 : ℝ) * x^2 + (1 / 2 : ℝ) * x^1 + (59 / 40 : ℝ) * y^2 + (-27 / 20 : ℝ) * y^1 + (-11 / 8 : ℝ) = 0 := by simp [period30] at ey; linear_combination ey
    have other : y = (373 / 400 : ℝ) * x^2 + (-269 / 200 : ℝ) * x + (113 / 80 : ℝ) := by linear_combination (59 / 70 : ℝ) * hxEq - (1 / 140 : ℝ) * hyEq
    have hpoly : (-483 / 800 : ℝ) * x^2 + (1099 / 400 : ℝ) * x^1 + (7 / 4 : ℝ) * y^2 + (-623 / 160 : ℝ) = 0 := by
      linear_combination (27 / 20 : ℝ) * hxEq - (-47 / 40 : ℝ) * hyEq
    try rw [other] at hpoly
    have htang : (2611 / 400 : ℝ) * x^1 * y^1 + (-483 / 400 : ℝ) * x^1 + (-1883 / 400 : ℝ) * y^1 + (1099 / 400 : ℝ) = 0 := by
      rw [arcA3Derivative30,arcB3Derivative30] at hzero
      simp only [wedge30] at hzero
      linear_combination hzero
    try rw [other] at htang
    have impossible : (1:ℝ)=0 := by
      linear_combination ((-98642461 / 135339008 : ℝ) * x^2 + (192752599 / 203008512 : ℝ) * x + (-162595549 / 135339008 : ℝ)) * hpoly + ((98642461 / 541356032 : ℝ) * x^3 + (-598921997 / 1624068096 : ℝ) * x^2 + (1001442709 / 1624068096 : ℝ) * x + (-10242595 / 77336576 : ℝ)) * htang
    norm_num at impossible
  · apply excludeA3B3Shift130 x y hx.1 hx.2 hy.1 hy.2
    · simp [period30] at ex; linear_combination ex
    · simp [period30] at ey; linear_combination ey
  · apply excludeA3B3Shift230 x y hx.1 hx.2 hy.1 hy.2
    · simp [period30] at ex; linear_combination ex
    · simp [period30] at ey; linear_combination ey

theorem vertex0Coordinates30 : flatVertex30 0 = ((0 : ℝ),(-1 / 4 : ℝ)) := by
  norm_num [flatVertex30]

theorem vertex1Coordinates30 : flatVertex30 1 = ((3 / 16 : ℝ),(1 / 8 : ℝ)) := by
  norm_num [flatVertex30]

theorem vertex2Coordinates30 : flatVertex30 2 = ((-3 / 16 : ℝ),(1 / 8 : ℝ)) := by
  norm_num [flatVertex30]

theorem vertex3Coordinates30 : flatVertex30 3 = ((-1 / 2 : ℝ),(1 : ℝ)) := by
  norm_num [flatVertex30]

theorem vertex4Coordinates30 : flatVertex30 4 = ((0 : ℝ),(0 : ℝ)) := by
  norm_num [flatVertex30]

theorem vertex5Coordinates30 : flatVertex30 5 = ((1 / 2 : ℝ),(1 : ℝ)) := by
  norm_num [flatVertex30]

theorem arcA1Avoids030 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 0 0 x) ≠ embedFlat30 (flatVertex30 0) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcA1Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex0Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 0 0 x).1 = (0 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 0 0 x).2 = (-1 / 4 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-4 / 5 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (0 : ℝ) := by linarith only [x1,ex]
  have qy0 : (0 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (5 / 4 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcA1Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (11 / 10 : ℝ) * x^2 + (-8 / 5 : ℝ) * x = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (3 / 4 : ℝ) * x^2 + (1 / 2 : ℝ) * x = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) * x = 0 := by
      linear_combination ((-3 / 7 : ℝ)) * X + ((22 / 35 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcA1Avoids130 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 0 0 x) ≠ embedFlat30 (flatVertex30 1) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcA1Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex1Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 0 0 x).1 = (3 / 16 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 0 0 x).2 = (1 / 8 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-79 / 80 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (-3 / 16 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-3 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (7 / 8 : ℝ) := by linarith only [y1,ey]
  interval_cases i <;> interval_cases j <;> norm_num at *

theorem arcA1Avoids230 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 0 0 x) ≠ embedFlat30 (flatVertex30 2) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcA1Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex2Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 0 0 x).1 = (-3 / 16 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 0 0 x).2 = (1 / 8 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-49 / 80 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (3 / 16 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-3 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (7 / 8 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcA1Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (11 / 10 : ℝ) * x^2 + (-8 / 5 : ℝ) * x + (3 / 16 : ℝ) = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (3 / 4 : ℝ) * x^2 + (1 / 2 : ℝ) * x + (-3 / 8 : ℝ) = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) = 0 := by
      linear_combination ((-44800 / 19797 : ℝ) * x + (-132080 / 59391 : ℝ)) * X + ((197120 / 59391 : ℝ) * x + (-224416 / 59391 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcA1Avoids330 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 0 0 x) ≠ embedFlat30 (flatVertex30 3) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcA1Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex3Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 0 0 x).1 = (-1 / 2 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 0 0 x).2 = (1 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-3 / 10 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (1 / 2 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-5 / 4 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (0 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcA1Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (11 / 10 : ℝ) * x^2 + (-8 / 5 : ℝ) * x + (1 / 2 : ℝ) = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (3 / 4 : ℝ) * x^2 + (1 / 2 : ℝ) * x + (-5 / 4 : ℝ) = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) * x + (-1 : ℝ) = 0 := by
      linear_combination ((-3 / 7 : ℝ)) * X + ((22 / 35 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcA1Avoids430 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 0 0 x) ≠ embedFlat30 (flatVertex30 4) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcA1Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex4Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 0 0 x).1 = (0 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 0 0 x).2 = (0 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-4 / 5 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (0 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-1 / 4 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (1 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcA1Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (11 / 10 : ℝ) * x^2 + (-8 / 5 : ℝ) * x = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (3 / 4 : ℝ) * x^2 + (1 / 2 : ℝ) * x + (-1 / 4 : ℝ) = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) = 0 := by
      linear_combination ((-700 / 333 : ℝ) * x + (-1730 / 999 : ℝ)) * X + ((3080 / 999 : ℝ) * x + (-4 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcA1Avoids530 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 0 0 x) ≠ embedFlat30 (flatVertex30 5) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcA1Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex5Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 0 0 x).1 = (1 / 2 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 0 0 x).2 = (1 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-13 / 10 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (-1 / 2 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-5 / 4 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (0 : ℝ) := by linarith only [y1,ey]
  interval_cases i <;> interval_cases j <;> norm_num at *

theorem arcA2Avoids030 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 0 1 x) ≠ embedFlat30 (flatVertex30 0) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcA2Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex0Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 0 1 x).1 = (0 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 0 1 x).2 = (-1 / 4 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (0 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (0 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-7 / 4 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (0 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcA2Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (0 : ℝ) = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (-7 / 4 : ℝ) * x = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) * x = 0 := by
      linear_combination ((0 : ℝ)) * X + ((-4 / 7 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcA2Avoids130 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 0 1 x) ≠ embedFlat30 (flatVertex30 1) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcA2Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex1Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 0 1 x).1 = (3 / 16 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 0 1 x).2 = (1 / 8 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-3 / 16 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (-3 / 16 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-17 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (-3 / 8 : ℝ) := by linarith only [y1,ey]
  interval_cases i <;> interval_cases j <;> norm_num at *

theorem arcA2Avoids230 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 0 1 x) ≠ embedFlat30 (flatVertex30 2) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcA2Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex2Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 0 1 x).1 = (-3 / 16 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 0 1 x).2 = (1 / 8 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (3 / 16 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (3 / 16 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-17 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (-3 / 8 : ℝ) := by linarith only [y1,ey]
  interval_cases i <;> interval_cases j <;> norm_num at *

theorem arcA2Avoids330 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 0 1 x) ≠ embedFlat30 (flatVertex30 3) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcA2Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex3Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 0 1 x).1 = (-1 / 2 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 0 1 x).2 = (1 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (1 / 2 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (1 / 2 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-3 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (-5 / 4 : ℝ) := by linarith only [y1,ey]
  interval_cases i <;> interval_cases j <;> norm_num at *

theorem arcA2Avoids430 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 0 1 x) ≠ embedFlat30 (flatVertex30 4) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcA2Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex4Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 0 1 x).1 = (0 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 0 1 x).2 = (0 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (0 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (0 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-2 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (-1 / 4 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = -1) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcA2Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (0 : ℝ) = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (-7 / 4 : ℝ) * x + (7 / 4 : ℝ) = 0 := by simp only [Int.cast_zero,Int.cast_one,Int.cast_neg] at ey; linear_combination ey
    have impossible : (1 : ℝ) * x + (-1 : ℝ) = 0 := by
      linear_combination ((0 : ℝ)) * X + ((-4 / 7 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcA2Avoids530 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 0 1 x) ≠ embedFlat30 (flatVertex30 5) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcA2Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex5Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 0 1 x).1 = (1 / 2 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 0 1 x).2 = (1 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-1 / 2 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (-1 / 2 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-3 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (-5 / 4 : ℝ) := by linarith only [y1,ey]
  interval_cases i <;> interval_cases j <;> norm_num at *

theorem arcA3Avoids030 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 0 2 x) ≠ embedFlat30 (flatVertex30 0) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcA3Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex0Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 0 2 x).1 = (0 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 0 2 x).2 = (-1 / 4 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (0 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (4 / 5 : ℝ) := by linarith only [x1,ex]
  have qy0 : (0 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (5 / 4 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcA3Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (-11 / 10 : ℝ) * x^2 + (8 / 5 : ℝ) * x = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (3 / 4 : ℝ) * x^2 + (1 / 2 : ℝ) * x = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) * x = 0 := by
      linear_combination ((3 / 7 : ℝ)) * X + ((22 / 35 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcA3Avoids130 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 0 2 x) ≠ embedFlat30 (flatVertex30 1) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcA3Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex1Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 0 2 x).1 = (3 / 16 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 0 2 x).2 = (1 / 8 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-3 / 16 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (49 / 80 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-3 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (7 / 8 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcA3Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (-11 / 10 : ℝ) * x^2 + (8 / 5 : ℝ) * x + (-3 / 16 : ℝ) = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (3 / 4 : ℝ) * x^2 + (1 / 2 : ℝ) * x + (-3 / 8 : ℝ) = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) = 0 := by
      linear_combination ((44800 / 19797 : ℝ) * x + (132080 / 59391 : ℝ)) * X + ((197120 / 59391 : ℝ) * x + (-224416 / 59391 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcA3Avoids230 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 0 2 x) ≠ embedFlat30 (flatVertex30 2) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcA3Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex2Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 0 2 x).1 = (-3 / 16 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 0 2 x).2 = (1 / 8 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (3 / 16 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (79 / 80 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-3 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (7 / 8 : ℝ) := by linarith only [y1,ey]
  interval_cases i <;> interval_cases j <;> norm_num at *

theorem arcA3Avoids330 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 0 2 x) ≠ embedFlat30 (flatVertex30 3) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcA3Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex3Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 0 2 x).1 = (-1 / 2 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 0 2 x).2 = (1 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (1 / 2 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (13 / 10 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-5 / 4 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (0 : ℝ) := by linarith only [y1,ey]
  interval_cases i <;> interval_cases j <;> norm_num at *

theorem arcA3Avoids430 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 0 2 x) ≠ embedFlat30 (flatVertex30 4) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcA3Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex4Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 0 2 x).1 = (0 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 0 2 x).2 = (0 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (0 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (4 / 5 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-1 / 4 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (1 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcA3Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (-11 / 10 : ℝ) * x^2 + (8 / 5 : ℝ) * x = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (3 / 4 : ℝ) * x^2 + (1 / 2 : ℝ) * x + (-1 / 4 : ℝ) = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) = 0 := by
      linear_combination ((700 / 333 : ℝ) * x + (1730 / 999 : ℝ)) * X + ((3080 / 999 : ℝ) * x + (-4 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcA3Avoids530 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 0 2 x) ≠ embedFlat30 (flatVertex30 5) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcA3Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex5Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 0 2 x).1 = (1 / 2 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 0 2 x).2 = (1 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-1 / 2 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (3 / 10 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-5 / 4 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (0 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcA3Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (-11 / 10 : ℝ) * x^2 + (8 / 5 : ℝ) * x + (-1 / 2 : ℝ) = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (3 / 4 : ℝ) * x^2 + (1 / 2 : ℝ) * x + (-5 / 4 : ℝ) = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) * x + (-1 : ℝ) = 0 := by
      linear_combination ((3 / 7 : ℝ)) * X + ((22 / 35 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcB1Avoids030 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 1 0 x) ≠ embedFlat30 (flatVertex30 0) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcB1Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex0Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 1 0 x).1 = (0 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 1 0 x).2 = (-1 / 4 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-1 / 2 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (2 / 5 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-3 / 4 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (3 / 8 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcB1Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (-89 / 80 : ℝ) * x^2 + (17 / 40 : ℝ) * x + (3 / 16 : ℝ) = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (29 / 40 : ℝ) * x^2 + (-37 / 20 : ℝ) * x + (3 / 8 : ℝ) = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) = 0 := by
      linear_combination ((-129920 / 59391 : ℝ) * x + (290456 / 59391 : ℝ)) * X + ((-199360 / 59391 : ℝ) * x + (13148 / 59391 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcB1Avoids130 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 1 0 x) ≠ embedFlat30 (flatVertex30 1) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcB1Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex1Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 1 0 x).1 = (3 / 16 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 1 0 x).2 = (1 / 8 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-11 / 16 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (17 / 80 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-9 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (0 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcB1Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (-89 / 80 : ℝ) * x^2 + (17 / 40 : ℝ) * x = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (29 / 40 : ℝ) * x^2 + (-37 / 20 : ℝ) * x = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) * x = 0 := by
      linear_combination ((-29 / 70 : ℝ)) * X + ((-89 / 140 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcB1Avoids230 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 1 0 x) ≠ embedFlat30 (flatVertex30 2) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcB1Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex2Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 1 0 x).1 = (-3 / 16 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 1 0 x).2 = (1 / 8 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-5 / 16 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (47 / 80 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-9 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (0 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcB1Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (-89 / 80 : ℝ) * x^2 + (17 / 40 : ℝ) * x + (3 / 8 : ℝ) = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (29 / 40 : ℝ) * x^2 + (-37 / 20 : ℝ) * x = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) = 0 := by
      linear_combination ((-129920 / 116751 : ℝ) * x + (8 / 3 : ℝ)) * X + ((-199360 / 116751 : ℝ) * x + (45188 / 116751 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcB1Avoids330 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 1 0 x) ≠ embedFlat30 (flatVertex30 3) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcB1Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex3Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 1 0 x).1 = (-1 / 2 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 1 0 x).2 = (1 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (0 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (9 / 10 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-2 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (-7 / 8 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = -1) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcB1Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (-89 / 80 : ℝ) * x^2 + (17 / 40 : ℝ) * x + (11 / 16 : ℝ) = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (29 / 40 : ℝ) * x^2 + (-37 / 20 : ℝ) * x + (9 / 8 : ℝ) = 0 := by simp only [Int.cast_zero,Int.cast_one,Int.cast_neg] at ey; linear_combination ey
    have impossible : (1 : ℝ) * x + (-1 : ℝ) = 0 := by
      linear_combination ((-29 / 70 : ℝ)) * X + ((-89 / 140 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcB1Avoids430 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 1 0 x) ≠ embedFlat30 (flatVertex30 4) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcB1Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex4Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 1 0 x).1 = (0 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 1 0 x).2 = (0 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-1 / 2 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (2 / 5 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-1 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (1 / 8 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcB1Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (-89 / 80 : ℝ) * x^2 + (17 / 40 : ℝ) * x + (3 / 16 : ℝ) = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (29 / 40 : ℝ) * x^2 + (-37 / 20 : ℝ) * x + (1 / 8 : ℝ) = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) = 0 := by
      linear_combination ((-2030 / 999 : ℝ) * x + (4861 / 999 : ℝ)) * X + ((-3115 / 999 : ℝ) * x + (467 / 666 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcB1Avoids530 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 1 0 x) ≠ embedFlat30 (flatVertex30 5) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcB1Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex5Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 1 0 x).1 = (1 / 2 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 1 0 x).2 = (1 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-1 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (-1 / 10 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-2 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (-7 / 8 : ℝ) := by linarith only [y1,ey]
  interval_cases i <;> interval_cases j <;> norm_num at *

theorem arcB2Avoids030 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 1 1 x) ≠ embedFlat30 (flatVertex30 0) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcB2Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex0Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 1 1 x).1 = (0 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 1 1 x).2 = (-1 / 4 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (3 / 16 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (3 / 2 : ℝ) := by linarith only [x1,ex]
  have qy0 : (3 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (5 / 4 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 1 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcB2Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (21 / 16 : ℝ) * x + (-21 / 16 : ℝ) = 0 := by simp only [Int.cast_one] at ex; linear_combination ex
    have Y : (7 / 8 : ℝ) * x + (-5 / 8 : ℝ) = 0 := by simp only [Int.cast_zero,Int.cast_one] at ey; linear_combination ey
    have impossible : (1 : ℝ) = 0 := by
      linear_combination ((-8 / 3 : ℝ)) * X + ((4 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcB2Avoids130 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 1 1 x) ≠ embedFlat30 (flatVertex30 1) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcB2Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex1Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 1 1 x).1 = (3 / 16 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 1 1 x).2 = (1 / 8 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (0 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (21 / 16 : ℝ) := by linarith only [x1,ex]
  have qy0 : (0 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (7 / 8 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcB2Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (21 / 16 : ℝ) * x = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (7 / 8 : ℝ) * x = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) * x = 0 := by
      linear_combination ((0 : ℝ)) * X + ((8 / 7 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcB2Avoids230 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 1 1 x) ≠ embedFlat30 (flatVertex30 2) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcB2Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex2Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 1 1 x).1 = (-3 / 16 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 1 1 x).2 = (1 / 8 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (3 / 8 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (27 / 16 : ℝ) := by linarith only [x1,ex]
  have qy0 : (0 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (7 / 8 : ℝ) := by linarith only [y1,ey]
  interval_cases i <;> interval_cases j <;> norm_num at *

theorem arcB2Avoids330 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 1 1 x) ≠ embedFlat30 (flatVertex30 3) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcB2Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex3Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 1 1 x).1 = (-1 / 2 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 1 1 x).2 = (1 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (11 / 16 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (2 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-7 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (0 : ℝ) := by linarith only [y1,ey]
  interval_cases i <;> interval_cases j <;> norm_num at *

theorem arcB2Avoids430 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 1 1 x) ≠ embedFlat30 (flatVertex30 4) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcB2Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex4Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 1 1 x).1 = (0 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 1 1 x).2 = (0 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (3 / 16 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (3 / 2 : ℝ) := by linarith only [x1,ex]
  have qy0 : (1 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (1 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 1 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcB2Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (21 / 16 : ℝ) * x + (-21 / 16 : ℝ) = 0 := by simp only [Int.cast_one] at ex; linear_combination ex
    have Y : (7 / 8 : ℝ) * x + (-7 / 8 : ℝ) = 0 := by simp only [Int.cast_zero,Int.cast_one] at ey; linear_combination ey
    have impossible : (1 : ℝ) * x + (-1 : ℝ) = 0 := by
      linear_combination ((0 : ℝ)) * X + ((8 / 7 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcB2Avoids530 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 1 1 x) ≠ embedFlat30 (flatVertex30 5) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcB2Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex5Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 1 1 x).1 = (1 / 2 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 1 1 x).2 = (1 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-5 / 16 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (1 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-7 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (0 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcB2Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (21 / 16 : ℝ) * x + (-5 / 16 : ℝ) = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (7 / 8 : ℝ) * x + (-7 / 8 : ℝ) = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) = 0 := by
      linear_combination ((1 : ℝ)) * X + ((-3 / 2 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcB3Avoids030 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 1 2 x) ≠ embedFlat30 (flatVertex30 0) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcB3Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex0Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 1 2 x).1 = (0 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 1 2 x).2 = (-1 / 4 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-1 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (3 / 16 : ℝ) := by linarith only [x1,ex]
  have qy0 : (1 / 4 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (21 / 20 : ℝ) := by linarith only [y1,ey]
  interval_cases i <;> interval_cases j <;> norm_num at *

theorem arcB3Avoids130 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 1 2 x) ≠ embedFlat30 (flatVertex30 1) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcB3Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex1Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 1 2 x).1 = (3 / 16 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 1 2 x).2 = (1 / 8 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-19 / 16 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (0 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-1 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (27 / 40 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcB3Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (-1 / 80 : ℝ) * x^2 + (-47 / 40 : ℝ) * x = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (-59 / 40 : ℝ) * x^2 + (27 / 20 : ℝ) * x = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) * x = 0 := by
      linear_combination ((-59 / 70 : ℝ)) * X + ((1 / 140 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcB3Avoids230 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 1 2 x) ≠ embedFlat30 (flatVertex30 2) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcB3Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex2Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 1 2 x).1 = (-3 / 16 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 1 2 x).2 = (1 / 8 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-13 / 16 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (3 / 8 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-1 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (27 / 40 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcB3Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (-1 / 80 : ℝ) * x^2 + (-47 / 40 : ℝ) * x + (3 / 8 : ℝ) = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (-59 / 40 : ℝ) * x^2 + (27 / 20 : ℝ) * x = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) = 0 := by
      linear_combination ((-264320 / 59391 : ℝ) * x + (8 / 3 : ℝ)) * X + ((2240 / 59391 : ℝ) * x + (211268 / 59391 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcB3Avoids330 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 1 2 x) ≠ embedFlat30 (flatVertex30 3) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcB3Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex3Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 1 2 x).1 = (-1 / 2 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 1 2 x).2 = (1 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-1 / 2 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (11 / 16 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-1 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (-1 / 5 : ℝ) := by linarith only [y1,ey]
  interval_cases i <;> interval_cases j <;> norm_num at *

theorem arcB3Avoids430 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 1 2 x) ≠ embedFlat30 (flatVertex30 4) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcB3Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex4Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 1 2 x).1 = (0 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 1 2 x).2 = (0 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-1 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (3 / 16 : ℝ) := by linarith only [x1,ex]
  have qy0 : (0 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (4 / 5 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcB3Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (-1 / 80 : ℝ) * x^2 + (-47 / 40 : ℝ) * x + (3 / 16 : ℝ) = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (-59 / 40 : ℝ) * x^2 + (27 / 20 : ℝ) * x + (1 / 8 : ℝ) = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) = 0 := by
      linear_combination ((-4130 / 999 : ℝ) * x + (3131 / 999 : ℝ)) * X + ((35 / 999 : ℝ) * x + (2197 / 666 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcB3Avoids530 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 1 2 x) ≠ embedFlat30 (flatVertex30 5) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcB3Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex5Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 1 2 x).1 = (1 / 2 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 1 2 x).2 = (1 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-3 / 2 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (-5 / 16 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-1 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (-1 / 5 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = -1 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcB3Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (-1 / 80 : ℝ) * x^2 + (-47 / 40 : ℝ) * x + (19 / 16 : ℝ) = 0 := by simp only [Int.cast_one,Int.cast_neg] at ex; linear_combination ex
    have Y : (-59 / 40 : ℝ) * x^2 + (27 / 20 : ℝ) * x + (1 / 8 : ℝ) = 0 := by simp only [Int.cast_zero,Int.cast_one,Int.cast_neg] at ey; linear_combination ey
    have impossible : (1 : ℝ) * x + (-1 : ℝ) = 0 := by
      linear_combination ((-59 / 70 : ℝ)) * X + ((1 / 140 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcC1Avoids030 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 2 0 x) ≠ embedFlat30 (flatVertex30 0) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcC1Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex0Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 2 0 x).1 = (0 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 2 0 x).2 = (-1 / 4 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-3 / 16 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (1 : ℝ) := by linarith only [x1,ex]
  have qy0 : (1 / 4 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (21 / 20 : ℝ) := by linarith only [y1,ey]
  interval_cases i <;> interval_cases j <;> norm_num at *

theorem arcC1Avoids130 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 2 0 x) ≠ embedFlat30 (flatVertex30 1) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcC1Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex1Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 2 0 x).1 = (3 / 16 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 2 0 x).2 = (1 / 8 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-3 / 8 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (13 / 16 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-1 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (27 / 40 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcC1Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (1 / 80 : ℝ) * x^2 + (47 / 40 : ℝ) * x + (-3 / 8 : ℝ) = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (-59 / 40 : ℝ) * x^2 + (27 / 20 : ℝ) * x = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) = 0 := by
      linear_combination ((264320 / 59391 : ℝ) * x + (-8 / 3 : ℝ)) * X + ((2240 / 59391 : ℝ) * x + (211268 / 59391 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcC1Avoids230 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 2 0 x) ≠ embedFlat30 (flatVertex30 2) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcC1Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex2Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 2 0 x).1 = (-3 / 16 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 2 0 x).2 = (1 / 8 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (0 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (19 / 16 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-1 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (27 / 40 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcC1Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (1 / 80 : ℝ) * x^2 + (47 / 40 : ℝ) * x = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (-59 / 40 : ℝ) * x^2 + (27 / 20 : ℝ) * x = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) * x = 0 := by
      linear_combination ((59 / 70 : ℝ)) * X + ((1 / 140 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcC1Avoids330 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 2 0 x) ≠ embedFlat30 (flatVertex30 3) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcC1Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex3Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 2 0 x).1 = (-1 / 2 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 2 0 x).2 = (1 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (5 / 16 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (3 / 2 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-1 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (-1 / 5 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 1 ∧ j = -1) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcC1Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (1 / 80 : ℝ) * x^2 + (47 / 40 : ℝ) * x + (-19 / 16 : ℝ) = 0 := by simp only [Int.cast_one] at ex; linear_combination ex
    have Y : (-59 / 40 : ℝ) * x^2 + (27 / 20 : ℝ) * x + (1 / 8 : ℝ) = 0 := by simp only [Int.cast_one,Int.cast_neg] at ey; linear_combination ey
    have impossible : (1 : ℝ) * x + (-1 : ℝ) = 0 := by
      linear_combination ((59 / 70 : ℝ)) * X + ((1 / 140 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcC1Avoids430 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 2 0 x) ≠ embedFlat30 (flatVertex30 4) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcC1Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex4Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 2 0 x).1 = (0 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 2 0 x).2 = (0 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-3 / 16 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (1 : ℝ) := by linarith only [x1,ex]
  have qy0 : (0 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (4 / 5 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcC1Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (1 / 80 : ℝ) * x^2 + (47 / 40 : ℝ) * x + (-3 / 16 : ℝ) = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (-59 / 40 : ℝ) * x^2 + (27 / 20 : ℝ) * x + (1 / 8 : ℝ) = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) = 0 := by
      linear_combination ((4130 / 999 : ℝ) * x + (-3131 / 999 : ℝ)) * X + ((35 / 999 : ℝ) * x + (2197 / 666 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcC1Avoids530 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 2 0 x) ≠ embedFlat30 (flatVertex30 5) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcC1Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex5Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 2 0 x).1 = (1 / 2 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 2 0 x).2 = (1 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-11 / 16 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (1 / 2 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-1 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (-1 / 5 : ℝ) := by linarith only [y1,ey]
  interval_cases i <;> interval_cases j <;> norm_num at *

theorem arcC2Avoids030 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 2 1 x) ≠ embedFlat30 (flatVertex30 0) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcC2Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex0Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 2 1 x).1 = (0 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 2 1 x).2 = (-1 / 4 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-3 / 2 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (-3 / 16 : ℝ) := by linarith only [x1,ex]
  have qy0 : (3 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (5 / 4 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = -1 ∧ j = 1) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcC2Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (-21 / 16 : ℝ) * x + (21 / 16 : ℝ) = 0 := by simp only [Int.cast_one,Int.cast_neg] at ex; linear_combination ex
    have Y : (7 / 8 : ℝ) * x + (-5 / 8 : ℝ) = 0 := by simp only [Int.cast_one,Int.cast_neg] at ey; linear_combination ey
    have impossible : (1 : ℝ) = 0 := by
      linear_combination ((8 / 3 : ℝ)) * X + ((4 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcC2Avoids130 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 2 1 x) ≠ embedFlat30 (flatVertex30 1) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcC2Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex1Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 2 1 x).1 = (3 / 16 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 2 1 x).2 = (1 / 8 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-27 / 16 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (-3 / 8 : ℝ) := by linarith only [x1,ex]
  have qy0 : (0 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (7 / 8 : ℝ) := by linarith only [y1,ey]
  interval_cases i <;> interval_cases j <;> norm_num at *

theorem arcC2Avoids230 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 2 1 x) ≠ embedFlat30 (flatVertex30 2) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcC2Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex2Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 2 1 x).1 = (-3 / 16 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 2 1 x).2 = (1 / 8 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-21 / 16 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (0 : ℝ) := by linarith only [x1,ex]
  have qy0 : (0 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (7 / 8 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcC2Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (-21 / 16 : ℝ) * x = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (7 / 8 : ℝ) * x = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) * x = 0 := by
      linear_combination ((0 : ℝ)) * X + ((8 / 7 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcC2Avoids330 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 2 1 x) ≠ embedFlat30 (flatVertex30 3) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcC2Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex3Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 2 1 x).1 = (-1 / 2 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 2 1 x).2 = (1 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-1 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (5 / 16 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-7 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (0 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcC2Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (-21 / 16 : ℝ) * x + (5 / 16 : ℝ) = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (7 / 8 : ℝ) * x + (-7 / 8 : ℝ) = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) = 0 := by
      linear_combination ((-1 : ℝ)) * X + ((-3 / 2 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcC2Avoids430 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 2 1 x) ≠ embedFlat30 (flatVertex30 4) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcC2Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex4Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 2 1 x).1 = (0 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 2 1 x).2 = (0 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-3 / 2 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (-3 / 16 : ℝ) := by linarith only [x1,ex]
  have qy0 : (1 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (1 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = -1 ∧ j = 1) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcC2Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (-21 / 16 : ℝ) * x + (21 / 16 : ℝ) = 0 := by simp only [Int.cast_one,Int.cast_neg] at ex; linear_combination ex
    have Y : (7 / 8 : ℝ) * x + (-7 / 8 : ℝ) = 0 := by simp only [Int.cast_one,Int.cast_neg] at ey; linear_combination ey
    have impossible : (1 : ℝ) * x + (-1 : ℝ) = 0 := by
      linear_combination ((0 : ℝ)) * X + ((8 / 7 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcC2Avoids530 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 2 1 x) ≠ embedFlat30 (flatVertex30 5) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcC2Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex5Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 2 1 x).1 = (1 / 2 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 2 1 x).2 = (1 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-2 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (-11 / 16 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-7 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (0 : ℝ) := by linarith only [y1,ey]
  interval_cases i <;> interval_cases j <;> norm_num at *

theorem arcC3Avoids030 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 2 2 x) ≠ embedFlat30 (flatVertex30 0) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcC3Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex0Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 2 2 x).1 = (0 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 2 2 x).2 = (-1 / 4 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-2 / 5 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (1 / 2 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-3 / 4 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (3 / 8 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcC3Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (89 / 80 : ℝ) * x^2 + (-17 / 40 : ℝ) * x + (-3 / 16 : ℝ) = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (29 / 40 : ℝ) * x^2 + (-37 / 20 : ℝ) * x + (3 / 8 : ℝ) = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) = 0 := by
      linear_combination ((129920 / 59391 : ℝ) * x + (-290456 / 59391 : ℝ)) * X + ((-199360 / 59391 : ℝ) * x + (13148 / 59391 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcC3Avoids130 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 2 2 x) ≠ embedFlat30 (flatVertex30 1) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcC3Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex1Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 2 2 x).1 = (3 / 16 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 2 2 x).2 = (1 / 8 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-47 / 80 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (5 / 16 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-9 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (0 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcC3Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (89 / 80 : ℝ) * x^2 + (-17 / 40 : ℝ) * x + (-3 / 8 : ℝ) = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (29 / 40 : ℝ) * x^2 + (-37 / 20 : ℝ) * x = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) = 0 := by
      linear_combination ((129920 / 116751 : ℝ) * x + (-8 / 3 : ℝ)) * X + ((-199360 / 116751 : ℝ) * x + (45188 / 116751 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcC3Avoids230 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 2 2 x) ≠ embedFlat30 (flatVertex30 2) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcC3Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex2Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 2 2 x).1 = (-3 / 16 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 2 2 x).2 = (1 / 8 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-17 / 80 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (11 / 16 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-9 / 8 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (0 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcC3Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (89 / 80 : ℝ) * x^2 + (-17 / 40 : ℝ) * x = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (29 / 40 : ℝ) * x^2 + (-37 / 20 : ℝ) * x = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) * x = 0 := by
      linear_combination ((29 / 70 : ℝ)) * X + ((-89 / 140 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcC3Avoids330 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 2 2 x) ≠ embedFlat30 (flatVertex30 3) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcC3Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex3Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 2 2 x).1 = (-1 / 2 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 2 2 x).2 = (1 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (1 / 10 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (1 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-2 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (-7 / 8 : ℝ) := by linarith only [y1,ey]
  interval_cases i <;> interval_cases j <;> norm_num at *

theorem arcC3Avoids430 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 2 2 x) ≠ embedFlat30 (flatVertex30 4) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcC3Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex4Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 2 2 x).1 = (0 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 2 2 x).2 = (0 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-2 / 5 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (1 / 2 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-1 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (1 / 8 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = 0) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcC3Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (89 / 80 : ℝ) * x^2 + (-17 / 40 : ℝ) * x + (-3 / 16 : ℝ) = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (29 / 40 : ℝ) * x^2 + (-37 / 20 : ℝ) * x + (1 / 8 : ℝ) = 0 := by simp only [Int.cast_zero] at ey; linear_combination ey
    have impossible : (1 : ℝ) = 0 := by
      linear_combination ((2030 / 999 : ℝ) * x + (-4861 / 999 : ℝ)) * X + ((-3115 / 999 : ℝ) * x + (467 / 666 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcC3Avoids530 {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    embedFlat30 (flatArc30 2 2 x) ≠ embedFlat30 (flatVertex30 5) := by
  intro he
  obtain ⟨i,j,h⟩ := embedFlat_eq30.mp he
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩ := arcC3Box30 (Set.Ioo_subset_Icc_self hx)
  rw [vertex5Coordinates30] at h
  have ex := congrArg Prod.fst h
  have ey := congrArg Prod.snd h
  change (flatArc30 2 2 x).1 = (1 / 2 : ℝ) + 3*(i:ℝ)/2 at ex
  change (flatArc30 2 2 x).2 = (1 : ℝ) + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-2:ℝ) ≤ (i:ℝ) := by linarith only [x0,ex]
  have ihi : (i:ℝ) ≤ 2 := by linarith only [x1,ex]
  have jlo : (-3:ℝ) ≤ (j:ℝ) := by linarith only [y0,ey,ihi]
  have jhi : (j:ℝ) ≤ 3 := by linarith only [y1,ey,ilo]
  have i0 : (-2:ℤ) ≤ i := by exact_mod_cast ilo
  have i1 : i ≤ (2:ℤ) := by exact_mod_cast ihi
  have j0 : (-3:ℤ) ≤ j := by exact_mod_cast jlo
  have j1 : j ≤ (3:ℤ) := by exact_mod_cast jhi
  have qx0 : (-9 / 10 : ℝ) ≤ 3*(i:ℝ)/2 := by linarith only [x0,ex]
  have qx1 : 3*(i:ℝ)/2 ≤ (0 : ℝ) := by linarith only [x1,ex]
  have qy0 : (-2 : ℝ) ≤ (i:ℝ)+2*(j:ℝ) := by linarith only [y0,ey]
  have qy1 : (i:ℝ)+2*(j:ℝ) ≤ (-7 / 8 : ℝ) := by linarith only [y1,ey]
  have fixed : (i = 0 ∧ j = -1) := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  rw [arcC3Coordinates30] at ex ey
  rcases fixed with ⟨rfl,rfl⟩
  · have X : (89 / 80 : ℝ) * x^2 + (-17 / 40 : ℝ) * x + (-11 / 16 : ℝ) = 0 := by simp only [Int.cast_zero] at ex; linear_combination ex
    have Y : (29 / 40 : ℝ) * x^2 + (-37 / 20 : ℝ) * x + (9 / 8 : ℝ) = 0 := by simp only [Int.cast_zero,Int.cast_one,Int.cast_neg] at ey; linear_combination ey
    have impossible : (1 : ℝ) * x + (-1 : ℝ) = 0 := by
      linear_combination ((29 / 70 : ℝ)) * X + ((-89 / 140 : ℝ)) * Y
    linarith only [impossible,hx.1,hx.2]

theorem arcA1Endpoint030 : embedFlat30 (flatArc30 0 0 0) = embedFlat30 (flatVertex30 0) := by
  apply embedFlat_eq30.mpr
  refine ⟨0,0,?_⟩
  rw [arcA1Coordinates30,vertex0Coordinates30]
  apply Prod.ext <;> norm_num [period30]

theorem arcA1Endpoint130 : embedFlat30 (flatArc30 0 0 1) = embedFlat30 (flatVertex30 3) := by
  apply embedFlat_eq30.mpr
  refine ⟨0,0,?_⟩
  rw [arcA1Coordinates30,vertex3Coordinates30]
  apply Prod.ext <;> norm_num [period30]

theorem arcA2Endpoint030 : embedFlat30 (flatArc30 0 1 0) = embedFlat30 (flatVertex30 0) := by
  apply embedFlat_eq30.mpr
  refine ⟨0,0,?_⟩
  rw [arcA2Coordinates30,vertex0Coordinates30]
  apply Prod.ext <;> norm_num [period30]

theorem arcA2Endpoint130 : embedFlat30 (flatArc30 0 1 1) = embedFlat30 (flatVertex30 4) := by
  apply embedFlat_eq30.mpr
  refine ⟨0,-1,?_⟩
  rw [arcA2Coordinates30,vertex4Coordinates30]
  apply Prod.ext <;> norm_num [period30]

theorem arcA3Endpoint030 : embedFlat30 (flatArc30 0 2 0) = embedFlat30 (flatVertex30 0) := by
  apply embedFlat_eq30.mpr
  refine ⟨0,0,?_⟩
  rw [arcA3Coordinates30,vertex0Coordinates30]
  apply Prod.ext <;> norm_num [period30]

theorem arcA3Endpoint130 : embedFlat30 (flatArc30 0 2 1) = embedFlat30 (flatVertex30 5) := by
  apply embedFlat_eq30.mpr
  refine ⟨0,0,?_⟩
  rw [arcA3Coordinates30,vertex5Coordinates30]
  apply Prod.ext <;> norm_num [period30]

theorem arcB1Endpoint030 : embedFlat30 (flatArc30 1 0 0) = embedFlat30 (flatVertex30 1) := by
  apply embedFlat_eq30.mpr
  refine ⟨0,0,?_⟩
  rw [arcB1Coordinates30,vertex1Coordinates30]
  apply Prod.ext <;> norm_num [period30]

theorem arcB1Endpoint130 : embedFlat30 (flatArc30 1 0 1) = embedFlat30 (flatVertex30 3) := by
  apply embedFlat_eq30.mpr
  refine ⟨0,-1,?_⟩
  rw [arcB1Coordinates30,vertex3Coordinates30]
  apply Prod.ext <;> norm_num [period30]

theorem arcB2Endpoint030 : embedFlat30 (flatArc30 1 1 0) = embedFlat30 (flatVertex30 1) := by
  apply embedFlat_eq30.mpr
  refine ⟨0,0,?_⟩
  rw [arcB2Coordinates30,vertex1Coordinates30]
  apply Prod.ext <;> norm_num [period30]

theorem arcB2Endpoint130 : embedFlat30 (flatArc30 1 1 1) = embedFlat30 (flatVertex30 4) := by
  apply embedFlat_eq30.mpr
  refine ⟨1,0,?_⟩
  rw [arcB2Coordinates30,vertex4Coordinates30]
  apply Prod.ext <;> norm_num [period30]

theorem arcB3Endpoint030 : embedFlat30 (flatArc30 1 2 0) = embedFlat30 (flatVertex30 1) := by
  apply embedFlat_eq30.mpr
  refine ⟨0,0,?_⟩
  rw [arcB3Coordinates30,vertex1Coordinates30]
  apply Prod.ext <;> norm_num [period30]

theorem arcB3Endpoint130 : embedFlat30 (flatArc30 1 2 1) = embedFlat30 (flatVertex30 5) := by
  apply embedFlat_eq30.mpr
  refine ⟨-1,0,?_⟩
  rw [arcB3Coordinates30,vertex5Coordinates30]
  apply Prod.ext <;> norm_num [period30]

theorem arcC1Endpoint030 : embedFlat30 (flatArc30 2 0 0) = embedFlat30 (flatVertex30 2) := by
  apply embedFlat_eq30.mpr
  refine ⟨0,0,?_⟩
  rw [arcC1Coordinates30,vertex2Coordinates30]
  apply Prod.ext <;> norm_num [period30]

theorem arcC1Endpoint130 : embedFlat30 (flatArc30 2 0 1) = embedFlat30 (flatVertex30 3) := by
  apply embedFlat_eq30.mpr
  refine ⟨1,-1,?_⟩
  rw [arcC1Coordinates30,vertex3Coordinates30]
  apply Prod.ext <;> norm_num [period30]

theorem arcC2Endpoint030 : embedFlat30 (flatArc30 2 1 0) = embedFlat30 (flatVertex30 2) := by
  apply embedFlat_eq30.mpr
  refine ⟨0,0,?_⟩
  rw [arcC2Coordinates30,vertex2Coordinates30]
  apply Prod.ext <;> norm_num [period30]

theorem arcC2Endpoint130 : embedFlat30 (flatArc30 2 1 1) = embedFlat30 (flatVertex30 4) := by
  apply embedFlat_eq30.mpr
  refine ⟨-1,1,?_⟩
  rw [arcC2Coordinates30,vertex4Coordinates30]
  apply Prod.ext <;> norm_num [period30]

theorem arcC3Endpoint030 : embedFlat30 (flatArc30 2 2 0) = embedFlat30 (flatVertex30 2) := by
  apply embedFlat_eq30.mpr
  refine ⟨0,0,?_⟩
  rw [arcC3Coordinates30,vertex2Coordinates30]
  apply Prod.ext <;> norm_num [period30]

theorem arcC3Endpoint130 : embedFlat30 (flatArc30 2 2 1) = embedFlat30 (flatVertex30 5) := by
  apply embedFlat_eq30.mpr
  refine ⟨0,-1,?_⟩
  rw [arcC3Coordinates30,vertex5Coordinates30]
  apply Prod.ext <;> norm_num [period30]

theorem allArcsAvoidVertices30 (a b : Fin 3) (v : Fin 6) {x : ℝ}
    (hx : x ∈ Set.Ioo (0:ℝ) 1) : embedFlat30 (flatArc30 a b x) ≠ embedFlat30 (flatVertex30 v) := by
  fin_cases a <;> fin_cases b <;> fin_cases v
  · exact arcA1Avoids030 hx
  · exact arcA1Avoids130 hx
  · exact arcA1Avoids230 hx
  · exact arcA1Avoids330 hx
  · exact arcA1Avoids430 hx
  · exact arcA1Avoids530 hx
  · exact arcA2Avoids030 hx
  · exact arcA2Avoids130 hx
  · exact arcA2Avoids230 hx
  · exact arcA2Avoids330 hx
  · exact arcA2Avoids430 hx
  · exact arcA2Avoids530 hx
  · exact arcA3Avoids030 hx
  · exact arcA3Avoids130 hx
  · exact arcA3Avoids230 hx
  · exact arcA3Avoids330 hx
  · exact arcA3Avoids430 hx
  · exact arcA3Avoids530 hx
  · exact arcB1Avoids030 hx
  · exact arcB1Avoids130 hx
  · exact arcB1Avoids230 hx
  · exact arcB1Avoids330 hx
  · exact arcB1Avoids430 hx
  · exact arcB1Avoids530 hx
  · exact arcB2Avoids030 hx
  · exact arcB2Avoids130 hx
  · exact arcB2Avoids230 hx
  · exact arcB2Avoids330 hx
  · exact arcB2Avoids430 hx
  · exact arcB2Avoids530 hx
  · exact arcB3Avoids030 hx
  · exact arcB3Avoids130 hx
  · exact arcB3Avoids230 hx
  · exact arcB3Avoids330 hx
  · exact arcB3Avoids430 hx
  · exact arcB3Avoids530 hx
  · exact arcC1Avoids030 hx
  · exact arcC1Avoids130 hx
  · exact arcC1Avoids230 hx
  · exact arcC1Avoids330 hx
  · exact arcC1Avoids430 hx
  · exact arcC1Avoids530 hx
  · exact arcC2Avoids030 hx
  · exact arcC2Avoids130 hx
  · exact arcC2Avoids230 hx
  · exact arcC2Avoids330 hx
  · exact arcC2Avoids430 hx
  · exact arcC2Avoids530 hx
  · exact arcC3Avoids030 hx
  · exact arcC3Avoids130 hx
  · exact arcC3Avoids230 hx
  · exact arcC3Avoids330 hx
  · exact arcC3Avoids430 hx
  · exact arcC3Avoids530 hx

theorem arcA1RegularFlat30 {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : deriv (flatArc30 0 0) t ≠ 0 := by
  intro zero
  have h := congrArg Prod.snd zero
  rw [arcA1Derivative30] at h
  change (3 / 2 : ℝ) * t + (1 / 2 : ℝ) = 0 at h
  linarith only [h,ht.1,ht.2]

theorem arcA1Simple30 : Set.InjOn (fun t => embedFlat30 (flatArc30 0 0 t)) (Set.Icc (0:ℝ) 1) := by
  intro x hx y hy meet
  obtain ⟨i,j,he⟩ := embedFlat_eq30.mp meet
  obtain ⟨⟨ax,bx⟩,⟨ay,byy⟩⟩ := arcA1Box30 hx
  obtain ⟨⟨cx,dx⟩,⟨cy,dy⟩⟩ := arcA1Box30 hy
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change (flatArc30 0 0 x).1 = (flatArc30 0 0 y).1 + 3*(i:ℝ)/2 at h₁
  change (flatArc30 0 0 x).2 = (flatArc30 0 0 y).2 + ((i:ℝ)+2*(j:ℝ)) at h₂
  have lowerI : (-1:ℝ) < (i:ℝ) := by linarith only [h₁,ax,dx]
  have upperI : (i:ℝ) < 1 := by linarith only [h₁,bx,cx]
  have lowerI' : (-1:ℤ) < i := by exact_mod_cast lowerI
  have upperI' : i < 1 := by exact_mod_cast upperI
  have i0 : i=0 := by omega
  norm_num [i0] at h₁ h₂
  have lowerJ : (-1:ℝ) < (j:ℝ) := by linarith only [h₂,ay,dy]
  have upperJ : (j:ℝ) < 1 := by linarith only [h₂,byy,cy]
  have lowerJ' : (-1:ℤ) < j := by exact_mod_cast lowerJ
  have upperJ' : j < 1 := by exact_mod_cast upperJ
  have j0 : j=0 := by omega
  norm_num [j0] at h₂
  rw [arcA1Coordinates30,arcA1Coordinates30] at h₂
  have factor : (x-y)*((3 / 4 : ℝ)*(x+y)+(1 / 2 : ℝ)) = 0 := by
    linear_combination h₂
  have factorNe : (3 / 4 : ℝ)*(x+y)+(1 / 2 : ℝ) ≠ 0 := by
    intro zero
    linarith only [zero,hx.1,hx.2,hy.1,hy.2]
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right factorNe)

theorem arcA2RegularFlat30 {t : ℝ} (_ht : t ∈ Set.Icc (0:ℝ) 1) : deriv (flatArc30 0 1) t ≠ 0 := by
  intro zero
  have h := congrArg Prod.snd zero
  rw [arcA2Derivative30] at h
  change (-7 / 4 : ℝ) = 0 at h
  norm_num at h

theorem arcA2Simple30 : Set.InjOn (fun t => embedFlat30 (flatArc30 0 1 t)) (Set.Icc (0:ℝ) 1) := by
  intro x hx y hy meet
  obtain ⟨i,j,he⟩ := embedFlat_eq30.mp meet
  obtain ⟨⟨ax,bx⟩,⟨ay,byy⟩⟩ := arcA2Box30 hx
  obtain ⟨⟨cx,dx⟩,⟨cy,dy⟩⟩ := arcA2Box30 hy
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change (flatArc30 0 1 x).1 = (flatArc30 0 1 y).1 + 3*(i:ℝ)/2 at h₁
  change (flatArc30 0 1 x).2 = (flatArc30 0 1 y).2 + ((i:ℝ)+2*(j:ℝ)) at h₂
  have lowerI : (-1:ℝ) < (i:ℝ) := by linarith only [h₁,ax,dx]
  have upperI : (i:ℝ) < 1 := by linarith only [h₁,bx,cx]
  have lowerI' : (-1:ℤ) < i := by exact_mod_cast lowerI
  have upperI' : i < 1 := by exact_mod_cast upperI
  have i0 : i=0 := by omega
  norm_num [i0] at h₁ h₂
  have lowerJ : (-1:ℝ) < (j:ℝ) := by linarith only [h₂,ay,dy]
  have upperJ : (j:ℝ) < 1 := by linarith only [h₂,byy,cy]
  have lowerJ' : (-1:ℤ) < j := by exact_mod_cast lowerJ
  have upperJ' : j < 1 := by exact_mod_cast upperJ
  have j0 : j=0 := by omega
  norm_num [j0] at h₂
  rw [arcA2Coordinates30,arcA2Coordinates30] at h₂
  have factor : (x-y)*((0 : ℝ)*(x+y)+(-7 / 4 : ℝ)) = 0 := by
    linear_combination h₂
  have factorNe : (0 : ℝ)*(x+y)+(-7 / 4 : ℝ) ≠ 0 := by
    intro zero
    linarith only [zero,hx.1,hx.2,hy.1,hy.2]
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right factorNe)

theorem arcA3RegularFlat30 {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : deriv (flatArc30 0 2) t ≠ 0 := by
  intro zero
  have h := congrArg Prod.snd zero
  rw [arcA3Derivative30] at h
  change (3 / 2 : ℝ) * t + (1 / 2 : ℝ) = 0 at h
  linarith only [h,ht.1,ht.2]

theorem arcA3Simple30 : Set.InjOn (fun t => embedFlat30 (flatArc30 0 2 t)) (Set.Icc (0:ℝ) 1) := by
  intro x hx y hy meet
  obtain ⟨i,j,he⟩ := embedFlat_eq30.mp meet
  obtain ⟨⟨ax,bx⟩,⟨ay,byy⟩⟩ := arcA3Box30 hx
  obtain ⟨⟨cx,dx⟩,⟨cy,dy⟩⟩ := arcA3Box30 hy
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change (flatArc30 0 2 x).1 = (flatArc30 0 2 y).1 + 3*(i:ℝ)/2 at h₁
  change (flatArc30 0 2 x).2 = (flatArc30 0 2 y).2 + ((i:ℝ)+2*(j:ℝ)) at h₂
  have lowerI : (-1:ℝ) < (i:ℝ) := by linarith only [h₁,ax,dx]
  have upperI : (i:ℝ) < 1 := by linarith only [h₁,bx,cx]
  have lowerI' : (-1:ℤ) < i := by exact_mod_cast lowerI
  have upperI' : i < 1 := by exact_mod_cast upperI
  have i0 : i=0 := by omega
  norm_num [i0] at h₁ h₂
  have lowerJ : (-1:ℝ) < (j:ℝ) := by linarith only [h₂,ay,dy]
  have upperJ : (j:ℝ) < 1 := by linarith only [h₂,byy,cy]
  have lowerJ' : (-1:ℤ) < j := by exact_mod_cast lowerJ
  have upperJ' : j < 1 := by exact_mod_cast upperJ
  have j0 : j=0 := by omega
  norm_num [j0] at h₂
  rw [arcA3Coordinates30,arcA3Coordinates30] at h₂
  have factor : (x-y)*((3 / 4 : ℝ)*(x+y)+(1 / 2 : ℝ)) = 0 := by
    linear_combination h₂
  have factorNe : (3 / 4 : ℝ)*(x+y)+(1 / 2 : ℝ) ≠ 0 := by
    intro zero
    linarith only [zero,hx.1,hx.2,hy.1,hy.2]
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right factorNe)

theorem arcB1RegularFlat30 {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : deriv (flatArc30 1 0) t ≠ 0 := by
  intro zero
  have h := congrArg Prod.snd zero
  rw [arcB1Derivative30] at h
  change (29 / 20 : ℝ) * t + (-37 / 20 : ℝ) = 0 at h
  linarith only [h,ht.1,ht.2]

theorem arcB1Simple30 : Set.InjOn (fun t => embedFlat30 (flatArc30 1 0 t)) (Set.Icc (0:ℝ) 1) := by
  intro x hx y hy meet
  obtain ⟨i,j,he⟩ := embedFlat_eq30.mp meet
  obtain ⟨⟨ax,bx⟩,⟨ay,byy⟩⟩ := arcB1Box30 hx
  obtain ⟨⟨cx,dx⟩,⟨cy,dy⟩⟩ := arcB1Box30 hy
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change (flatArc30 1 0 x).1 = (flatArc30 1 0 y).1 + 3*(i:ℝ)/2 at h₁
  change (flatArc30 1 0 x).2 = (flatArc30 1 0 y).2 + ((i:ℝ)+2*(j:ℝ)) at h₂
  have lowerI : (-1:ℝ) < (i:ℝ) := by linarith only [h₁,ax,dx]
  have upperI : (i:ℝ) < 1 := by linarith only [h₁,bx,cx]
  have lowerI' : (-1:ℤ) < i := by exact_mod_cast lowerI
  have upperI' : i < 1 := by exact_mod_cast upperI
  have i0 : i=0 := by omega
  norm_num [i0] at h₁ h₂
  have lowerJ : (-1:ℝ) < (j:ℝ) := by linarith only [h₂,ay,dy]
  have upperJ : (j:ℝ) < 1 := by linarith only [h₂,byy,cy]
  have lowerJ' : (-1:ℤ) < j := by exact_mod_cast lowerJ
  have upperJ' : j < 1 := by exact_mod_cast upperJ
  have j0 : j=0 := by omega
  norm_num [j0] at h₂
  rw [arcB1Coordinates30,arcB1Coordinates30] at h₂
  have factor : (x-y)*((29 / 40 : ℝ)*(x+y)+(-37 / 20 : ℝ)) = 0 := by
    linear_combination h₂
  have factorNe : (29 / 40 : ℝ)*(x+y)+(-37 / 20 : ℝ) ≠ 0 := by
    intro zero
    linarith only [zero,hx.1,hx.2,hy.1,hy.2]
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right factorNe)

theorem arcB2RegularFlat30 {t : ℝ} (_ht : t ∈ Set.Icc (0:ℝ) 1) : deriv (flatArc30 1 1) t ≠ 0 := by
  intro zero
  have h := congrArg Prod.fst zero
  rw [arcB2Derivative30] at h
  change (21 / 16 : ℝ) = 0 at h
  norm_num at h

theorem arcB2Simple30 : Set.InjOn (fun t => embedFlat30 (flatArc30 1 1 t)) (Set.Icc (0:ℝ) 1) := by
  intro x hx y hy meet
  obtain ⟨i,j,he⟩ := embedFlat_eq30.mp meet
  obtain ⟨⟨ax,bx⟩,⟨ay,byy⟩⟩ := arcB2Box30 hx
  obtain ⟨⟨cx,dx⟩,⟨cy,dy⟩⟩ := arcB2Box30 hy
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change (flatArc30 1 1 x).1 = (flatArc30 1 1 y).1 + 3*(i:ℝ)/2 at h₁
  change (flatArc30 1 1 x).2 = (flatArc30 1 1 y).2 + ((i:ℝ)+2*(j:ℝ)) at h₂
  have lowerI : (-1:ℝ) < (i:ℝ) := by linarith only [h₁,ax,dx]
  have upperI : (i:ℝ) < 1 := by linarith only [h₁,bx,cx]
  have lowerI' : (-1:ℤ) < i := by exact_mod_cast lowerI
  have upperI' : i < 1 := by exact_mod_cast upperI
  have i0 : i=0 := by omega
  norm_num [i0] at h₁ h₂
  have lowerJ : (-1:ℝ) < (j:ℝ) := by linarith only [h₂,ay,dy]
  have upperJ : (j:ℝ) < 1 := by linarith only [h₂,byy,cy]
  have lowerJ' : (-1:ℤ) < j := by exact_mod_cast lowerJ
  have upperJ' : j < 1 := by exact_mod_cast upperJ
  have j0 : j=0 := by omega
  norm_num [j0] at h₂
  rw [arcB2Coordinates30,arcB2Coordinates30] at h₁
  have factor : (x-y)*((0 : ℝ)*(x+y)+(21 / 16 : ℝ)) = 0 := by
    linear_combination h₁
  have factorNe : (0 : ℝ)*(x+y)+(21 / 16 : ℝ) ≠ 0 := by
    intro zero
    linarith only [zero,hx.1,hx.2,hy.1,hy.2]
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right factorNe)

theorem arcB3RegularFlat30 {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : deriv (flatArc30 1 2) t ≠ 0 := by
  intro zero
  have h := congrArg Prod.fst zero
  rw [arcB3Derivative30] at h
  change (-1 / 40 : ℝ) * t + (-47 / 40 : ℝ) = 0 at h
  linarith only [h,ht.1,ht.2]

theorem arcB3Simple30 : Set.InjOn (fun t => embedFlat30 (flatArc30 1 2 t)) (Set.Icc (0:ℝ) 1) := by
  intro x hx y hy meet
  obtain ⟨i,j,he⟩ := embedFlat_eq30.mp meet
  obtain ⟨⟨ax,bx⟩,⟨ay,byy⟩⟩ := arcB3Box30 hx
  obtain ⟨⟨cx,dx⟩,⟨cy,dy⟩⟩ := arcB3Box30 hy
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change (flatArc30 1 2 x).1 = (flatArc30 1 2 y).1 + 3*(i:ℝ)/2 at h₁
  change (flatArc30 1 2 x).2 = (flatArc30 1 2 y).2 + ((i:ℝ)+2*(j:ℝ)) at h₂
  have lowerI : (-1:ℝ) < (i:ℝ) := by linarith only [h₁,ax,dx]
  have upperI : (i:ℝ) < 1 := by linarith only [h₁,bx,cx]
  have lowerI' : (-1:ℤ) < i := by exact_mod_cast lowerI
  have upperI' : i < 1 := by exact_mod_cast upperI
  have i0 : i=0 := by omega
  norm_num [i0] at h₁ h₂
  have lowerJ : (-1:ℝ) < (j:ℝ) := by linarith only [h₂,ay,dy]
  have upperJ : (j:ℝ) < 1 := by linarith only [h₂,byy,cy]
  have lowerJ' : (-1:ℤ) < j := by exact_mod_cast lowerJ
  have upperJ' : j < 1 := by exact_mod_cast upperJ
  have j0 : j=0 := by omega
  norm_num [j0] at h₂
  rw [arcB3Coordinates30,arcB3Coordinates30] at h₁
  have factor : (x-y)*((-1 / 80 : ℝ)*(x+y)+(-47 / 40 : ℝ)) = 0 := by
    linear_combination h₁
  have factorNe : (-1 / 80 : ℝ)*(x+y)+(-47 / 40 : ℝ) ≠ 0 := by
    intro zero
    linarith only [zero,hx.1,hx.2,hy.1,hy.2]
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right factorNe)

theorem arcC1RegularFlat30 {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : deriv (flatArc30 2 0) t ≠ 0 := by
  intro zero
  have h := congrArg Prod.fst zero
  rw [arcC1Derivative30] at h
  change (1 / 40 : ℝ) * t + (47 / 40 : ℝ) = 0 at h
  linarith only [h,ht.1,ht.2]

theorem arcC1Simple30 : Set.InjOn (fun t => embedFlat30 (flatArc30 2 0 t)) (Set.Icc (0:ℝ) 1) := by
  intro x hx y hy meet
  obtain ⟨i,j,he⟩ := embedFlat_eq30.mp meet
  obtain ⟨⟨ax,bx⟩,⟨ay,byy⟩⟩ := arcC1Box30 hx
  obtain ⟨⟨cx,dx⟩,⟨cy,dy⟩⟩ := arcC1Box30 hy
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change (flatArc30 2 0 x).1 = (flatArc30 2 0 y).1 + 3*(i:ℝ)/2 at h₁
  change (flatArc30 2 0 x).2 = (flatArc30 2 0 y).2 + ((i:ℝ)+2*(j:ℝ)) at h₂
  have lowerI : (-1:ℝ) < (i:ℝ) := by linarith only [h₁,ax,dx]
  have upperI : (i:ℝ) < 1 := by linarith only [h₁,bx,cx]
  have lowerI' : (-1:ℤ) < i := by exact_mod_cast lowerI
  have upperI' : i < 1 := by exact_mod_cast upperI
  have i0 : i=0 := by omega
  norm_num [i0] at h₁ h₂
  have lowerJ : (-1:ℝ) < (j:ℝ) := by linarith only [h₂,ay,dy]
  have upperJ : (j:ℝ) < 1 := by linarith only [h₂,byy,cy]
  have lowerJ' : (-1:ℤ) < j := by exact_mod_cast lowerJ
  have upperJ' : j < 1 := by exact_mod_cast upperJ
  have j0 : j=0 := by omega
  norm_num [j0] at h₂
  rw [arcC1Coordinates30,arcC1Coordinates30] at h₁
  have factor : (x-y)*((1 / 80 : ℝ)*(x+y)+(47 / 40 : ℝ)) = 0 := by
    linear_combination h₁
  have factorNe : (1 / 80 : ℝ)*(x+y)+(47 / 40 : ℝ) ≠ 0 := by
    intro zero
    linarith only [zero,hx.1,hx.2,hy.1,hy.2]
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right factorNe)

theorem arcC2RegularFlat30 {t : ℝ} (_ht : t ∈ Set.Icc (0:ℝ) 1) : deriv (flatArc30 2 1) t ≠ 0 := by
  intro zero
  have h := congrArg Prod.fst zero
  rw [arcC2Derivative30] at h
  change (-21 / 16 : ℝ) = 0 at h
  norm_num at h

theorem arcC2Simple30 : Set.InjOn (fun t => embedFlat30 (flatArc30 2 1 t)) (Set.Icc (0:ℝ) 1) := by
  intro x hx y hy meet
  obtain ⟨i,j,he⟩ := embedFlat_eq30.mp meet
  obtain ⟨⟨ax,bx⟩,⟨ay,byy⟩⟩ := arcC2Box30 hx
  obtain ⟨⟨cx,dx⟩,⟨cy,dy⟩⟩ := arcC2Box30 hy
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change (flatArc30 2 1 x).1 = (flatArc30 2 1 y).1 + 3*(i:ℝ)/2 at h₁
  change (flatArc30 2 1 x).2 = (flatArc30 2 1 y).2 + ((i:ℝ)+2*(j:ℝ)) at h₂
  have lowerI : (-1:ℝ) < (i:ℝ) := by linarith only [h₁,ax,dx]
  have upperI : (i:ℝ) < 1 := by linarith only [h₁,bx,cx]
  have lowerI' : (-1:ℤ) < i := by exact_mod_cast lowerI
  have upperI' : i < 1 := by exact_mod_cast upperI
  have i0 : i=0 := by omega
  norm_num [i0] at h₁ h₂
  have lowerJ : (-1:ℝ) < (j:ℝ) := by linarith only [h₂,ay,dy]
  have upperJ : (j:ℝ) < 1 := by linarith only [h₂,byy,cy]
  have lowerJ' : (-1:ℤ) < j := by exact_mod_cast lowerJ
  have upperJ' : j < 1 := by exact_mod_cast upperJ
  have j0 : j=0 := by omega
  norm_num [j0] at h₂
  rw [arcC2Coordinates30,arcC2Coordinates30] at h₁
  have factor : (x-y)*((0 : ℝ)*(x+y)+(-21 / 16 : ℝ)) = 0 := by
    linear_combination h₁
  have factorNe : (0 : ℝ)*(x+y)+(-21 / 16 : ℝ) ≠ 0 := by
    intro zero
    linarith only [zero,hx.1,hx.2,hy.1,hy.2]
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right factorNe)

theorem arcC3RegularFlat30 {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : deriv (flatArc30 2 2) t ≠ 0 := by
  intro zero
  have h := congrArg Prod.snd zero
  rw [arcC3Derivative30] at h
  change (29 / 20 : ℝ) * t + (-37 / 20 : ℝ) = 0 at h
  linarith only [h,ht.1,ht.2]

theorem arcC3Simple30 : Set.InjOn (fun t => embedFlat30 (flatArc30 2 2 t)) (Set.Icc (0:ℝ) 1) := by
  intro x hx y hy meet
  obtain ⟨i,j,he⟩ := embedFlat_eq30.mp meet
  obtain ⟨⟨ax,bx⟩,⟨ay,byy⟩⟩ := arcC3Box30 hx
  obtain ⟨⟨cx,dx⟩,⟨cy,dy⟩⟩ := arcC3Box30 hy
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change (flatArc30 2 2 x).1 = (flatArc30 2 2 y).1 + 3*(i:ℝ)/2 at h₁
  change (flatArc30 2 2 x).2 = (flatArc30 2 2 y).2 + ((i:ℝ)+2*(j:ℝ)) at h₂
  have lowerI : (-1:ℝ) < (i:ℝ) := by linarith only [h₁,ax,dx]
  have upperI : (i:ℝ) < 1 := by linarith only [h₁,bx,cx]
  have lowerI' : (-1:ℤ) < i := by exact_mod_cast lowerI
  have upperI' : i < 1 := by exact_mod_cast upperI
  have i0 : i=0 := by omega
  norm_num [i0] at h₁ h₂
  have lowerJ : (-1:ℝ) < (j:ℝ) := by linarith only [h₂,ay,dy]
  have upperJ : (j:ℝ) < 1 := by linarith only [h₂,byy,cy]
  have lowerJ' : (-1:ℤ) < j := by exact_mod_cast lowerJ
  have upperJ' : j < 1 := by exact_mod_cast upperJ
  have j0 : j=0 := by omega
  norm_num [j0] at h₂
  rw [arcC3Coordinates30,arcC3Coordinates30] at h₂
  have factor : (x-y)*((29 / 40 : ℝ)*(x+y)+(-37 / 20 : ℝ)) = 0 := by
    linear_combination h₂
  have factorNe : (29 / 40 : ℝ)*(x+y)+(-37 / 20 : ℝ) ≠ 0 := by
    intro zero
    linarith only [zero,hx.1,hx.2,hy.1,hy.2]
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right factorNe)

def firstVertex30 (a : Fin 3) : Fin 6 := ⟨a.val,by omega⟩
def lastVertex30 (b : Fin 3) : Fin 6 := ⟨b.val+3,by omega⟩

theorem flatVertexBounds30 (v : Fin 6) :
    ((-1/2:ℝ) ≤ (flatVertex30 v).1 ∧ (flatVertex30 v).1 ≤ 1/2) ∧
    ((-1/4:ℝ) ≤ (flatVertex30 v).2 ∧ (flatVertex30 v).2 ≤ 1) := by
  fin_cases v <;> norm_num [flatVertex30]

theorem flatVerticesInjective30 : Function.Injective (fun v => embedFlat30 (flatVertex30 v)) := by
  intro v w h
  obtain ⟨i,j,e⟩ := embedFlat_eq30.mp h
  obtain ⟨⟨vx0,vx1⟩,⟨vy0,vy1⟩⟩ := flatVertexBounds30 v
  obtain ⟨⟨wx0,wx1⟩,⟨wy0,wy1⟩⟩ := flatVertexBounds30 w
  have ex := congrArg Prod.fst e
  have ey := congrArg Prod.snd e
  change (flatVertex30 v).1 = (flatVertex30 w).1 + 3*(i:ℝ)/2 at ex
  change (flatVertex30 v).2 = (flatVertex30 w).2 + ((i:ℝ)+2*(j:ℝ)) at ey
  have ilo : (-1:ℝ)<(i:ℝ) := by linarith only [ex,vx0,wx1]
  have ihi : (i:ℝ)<1 := by linarith only [ex,vx1,wx0]
  have il : (-1:ℤ) < i := by exact_mod_cast ilo
  have ih : i < 1 := by exact_mod_cast ihi
  have i0 : i=0 := by omega
  norm_num [i0] at ey
  have jlo : (-1:ℝ)<(j:ℝ) := by linarith only [ey,vy0,wy1]
  have jhi : (j:ℝ)<1 := by linarith only [ey,vy1,wy0]
  have jl : (-1:ℤ) < j := by exact_mod_cast jlo
  have jh : j < 1 := by exact_mod_cast jhi
  have j0 : j=0 := by omega
  have periodZero : period30 i j = 0 := by rw [i0,j0]; apply Prod.ext <;> norm_num [period30]
  have zero : flatVertex30 v = flatVertex30 w := by simpa only [periodZero,add_zero] using e
  fin_cases v <;> fin_cases w <;> norm_num [flatVertex30] at *

theorem flatArcsSmooth30 (a b : Fin 3) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (flatArc30 a b) := by
  unfold flatArc30 curve30
  dsimp only
  fun_prop

theorem derivativeSpin30 (a b : Fin 3) (t : ℝ) :
    deriv (flatArc30 (spin30 a) b) t = rotate30 (deriv (flatArc30 a b) t) := by
  fin_cases a <;> fin_cases b
  all_goals norm_num [spin30]
  all_goals
    simp only [arcA1Derivative30,arcA2Derivative30,arcA3Derivative30,arcB1Derivative30,
      arcB2Derivative30,arcB3Derivative30,arcC1Derivative30,arcC2Derivative30,arcC3Derivative30]
    apply Prod.ext <;> norm_num [rotate30] <;> ring

private theorem rotateMeetImp30 {p q : Flat30}
    (h : embedFlat30 (rotate30 p) = embedFlat30 (rotate30 q)) :
    embedFlat30 p = embedFlat30 q := by
  have rotateFwd (p q : Flat30) (h : embedFlat30 p=embedFlat30 q) :
      embedFlat30 (rotate30 p)=embedFlat30 (rotate30 q) := by
    obtain ⟨i,j,e⟩ := embedFlat_eq30.mp h
    apply embedFlat_eq30.mpr
    refine ⟨-i-j,i,?_⟩
    conv_lhs => rw [e]
    have addRotate : rotate30 (q+period30 i j) = rotate30 q + rotate30 (period30 i j) := by
      apply Prod.ext <;> simp [rotate30] <;> ring
    rw [addRotate,rotate_period30]
  simpa only [rotate_order30] using rotateFwd _ _ (rotateFwd _ _ h)

def baseTangentCondition30 (a b c d : Fin 3) : Prop :=
  ∀ {x y : ℝ}, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
    embedFlat30 (flatArc30 a b x) = embedFlat30 (flatArc30 c d y) →
    wedge30 (deriv (flatArc30 a b) x) (deriv (flatArc30 c d) y) ≠ 0

theorem tangentCondition_spin30 {a b c d : Fin 3} (base : baseTangentCondition30 a b c d) :
    baseTangentCondition30 (spin30 a) b (spin30 c) d := by
  intro x y hx hy he
  rw [spinArc30,spinArc30] at he
  have witness := base hx hy (rotateMeetImp30 he)
  rw [derivativeSpin30,derivativeSpin30]
  have same (p q : Flat30) : wedge30 (rotate30 p) (rotate30 q) = wedge30 p q := by
    simp [wedge30,rotate30]
    ring
  simpa only [same] using witness

theorem tangentCondition_swap30 {a b c d : Fin 3} (base : baseTangentCondition30 a b c d) :
    baseTangentCondition30 c d a b := by
  intro x y hx hy he zero
  have ne := base hy hx he.symm
  apply ne
  unfold wedge30 at zero ⊢
  linear_combination -zero

theorem allArcTangents30 (a b c d : Fin 3) (ne : (a,b) ≠ (c,d)) :
    baseTangentCondition30 a b c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
  · exact (ne rfl).elim
  · exact tangentsA1A230
  · exact tangentsA1A330
  · exact tangentsA1B130
  · exact tangentsA1B230
  · exact tangentsA1B330
  · exact tangentCondition_swap30 (tangentCondition_spin30 (a := 1) (b := 0) (c := 2) (d := 0) (tangentCondition_spin30 (a := 0) (b := 0) (c := 1) (d := 0) (tangentsA1B130)))
  · exact tangentCondition_swap30 (tangentCondition_spin30 (a := 1) (b := 1) (c := 2) (d := 0) (tangentCondition_spin30 (a := 0) (b := 1) (c := 1) (d := 0) (tangentsA2B130)))
  · exact tangentCondition_swap30 (tangentCondition_spin30 (a := 1) (b := 2) (c := 2) (d := 0) (tangentCondition_spin30 (a := 0) (b := 2) (c := 1) (d := 0) (tangentsA3B130)))
  · exact tangentCondition_swap30 (tangentsA1A230)
  · exact (ne rfl).elim
  · exact tangentsA2A330
  · exact tangentsA2B130
  · exact tangentsA2B230
  · exact tangentsA2B330
  · exact tangentCondition_swap30 (tangentCondition_spin30 (a := 1) (b := 0) (c := 2) (d := 1) (tangentCondition_spin30 (a := 0) (b := 0) (c := 1) (d := 1) (tangentsA1B230)))
  · exact tangentCondition_swap30 (tangentCondition_spin30 (a := 1) (b := 1) (c := 2) (d := 1) (tangentCondition_spin30 (a := 0) (b := 1) (c := 1) (d := 1) (tangentsA2B230)))
  · exact tangentCondition_swap30 (tangentCondition_spin30 (a := 1) (b := 2) (c := 2) (d := 1) (tangentCondition_spin30 (a := 0) (b := 2) (c := 1) (d := 1) (tangentsA3B230)))
  · exact tangentCondition_swap30 (tangentsA1A330)
  · exact tangentCondition_swap30 (tangentsA2A330)
  · exact (ne rfl).elim
  · exact tangentsA3B130
  · exact tangentsA3B230
  · exact tangentsA3B330
  · exact tangentCondition_swap30 (tangentCondition_spin30 (a := 1) (b := 0) (c := 2) (d := 2) (tangentCondition_spin30 (a := 0) (b := 0) (c := 1) (d := 2) (tangentsA1B330)))
  · exact tangentCondition_swap30 (tangentCondition_spin30 (a := 1) (b := 1) (c := 2) (d := 2) (tangentCondition_spin30 (a := 0) (b := 1) (c := 1) (d := 2) (tangentsA2B330)))
  · exact tangentCondition_swap30 (tangentCondition_spin30 (a := 1) (b := 2) (c := 2) (d := 2) (tangentCondition_spin30 (a := 0) (b := 2) (c := 1) (d := 2) (tangentsA3B330)))
  · exact tangentCondition_swap30 (tangentsA1B130)
  · exact tangentCondition_swap30 (tangentsA2B130)
  · exact tangentCondition_swap30 (tangentsA3B130)
  · exact (ne rfl).elim
  · exact tangentCondition_spin30 (a := 0) (b := 0) (c := 0) (d := 1) (tangentsA1A230)
  · exact tangentCondition_spin30 (a := 0) (b := 0) (c := 0) (d := 2) (tangentsA1A330)
  · exact tangentCondition_spin30 (a := 0) (b := 0) (c := 1) (d := 0) (tangentsA1B130)
  · exact tangentCondition_spin30 (a := 0) (b := 0) (c := 1) (d := 1) (tangentsA1B230)
  · exact tangentCondition_spin30 (a := 0) (b := 0) (c := 1) (d := 2) (tangentsA1B330)
  · exact tangentCondition_swap30 (tangentsA1B230)
  · exact tangentCondition_swap30 (tangentsA2B230)
  · exact tangentCondition_swap30 (tangentsA3B230)
  · exact tangentCondition_swap30 (tangentCondition_spin30 (a := 0) (b := 0) (c := 0) (d := 1) (tangentsA1A230))
  · exact (ne rfl).elim
  · exact tangentCondition_spin30 (a := 0) (b := 1) (c := 0) (d := 2) (tangentsA2A330)
  · exact tangentCondition_spin30 (a := 0) (b := 1) (c := 1) (d := 0) (tangentsA2B130)
  · exact tangentCondition_spin30 (a := 0) (b := 1) (c := 1) (d := 1) (tangentsA2B230)
  · exact tangentCondition_spin30 (a := 0) (b := 1) (c := 1) (d := 2) (tangentsA2B330)
  · exact tangentCondition_swap30 (tangentsA1B330)
  · exact tangentCondition_swap30 (tangentsA2B330)
  · exact tangentCondition_swap30 (tangentsA3B330)
  · exact tangentCondition_swap30 (tangentCondition_spin30 (a := 0) (b := 0) (c := 0) (d := 2) (tangentsA1A330))
  · exact tangentCondition_swap30 (tangentCondition_spin30 (a := 0) (b := 1) (c := 0) (d := 2) (tangentsA2A330))
  · exact (ne rfl).elim
  · exact tangentCondition_spin30 (a := 0) (b := 2) (c := 1) (d := 0) (tangentsA3B130)
  · exact tangentCondition_spin30 (a := 0) (b := 2) (c := 1) (d := 1) (tangentsA3B230)
  · exact tangentCondition_spin30 (a := 0) (b := 2) (c := 1) (d := 2) (tangentsA3B330)
  · exact tangentCondition_spin30 (a := 1) (b := 0) (c := 2) (d := 0) (tangentCondition_spin30 (a := 0) (b := 0) (c := 1) (d := 0) (tangentsA1B130))
  · exact tangentCondition_spin30 (a := 1) (b := 0) (c := 2) (d := 1) (tangentCondition_spin30 (a := 0) (b := 0) (c := 1) (d := 1) (tangentsA1B230))
  · exact tangentCondition_spin30 (a := 1) (b := 0) (c := 2) (d := 2) (tangentCondition_spin30 (a := 0) (b := 0) (c := 1) (d := 2) (tangentsA1B330))
  · exact tangentCondition_swap30 (tangentCondition_spin30 (a := 0) (b := 0) (c := 1) (d := 0) (tangentsA1B130))
  · exact tangentCondition_swap30 (tangentCondition_spin30 (a := 0) (b := 1) (c := 1) (d := 0) (tangentsA2B130))
  · exact tangentCondition_swap30 (tangentCondition_spin30 (a := 0) (b := 2) (c := 1) (d := 0) (tangentsA3B130))
  · exact (ne rfl).elim
  · exact tangentCondition_spin30 (a := 1) (b := 0) (c := 1) (d := 1) (tangentCondition_spin30 (a := 0) (b := 0) (c := 0) (d := 1) (tangentsA1A230))
  · exact tangentCondition_spin30 (a := 1) (b := 0) (c := 1) (d := 2) (tangentCondition_spin30 (a := 0) (b := 0) (c := 0) (d := 2) (tangentsA1A330))
  · exact tangentCondition_spin30 (a := 1) (b := 1) (c := 2) (d := 0) (tangentCondition_spin30 (a := 0) (b := 1) (c := 1) (d := 0) (tangentsA2B130))
  · exact tangentCondition_spin30 (a := 1) (b := 1) (c := 2) (d := 1) (tangentCondition_spin30 (a := 0) (b := 1) (c := 1) (d := 1) (tangentsA2B230))
  · exact tangentCondition_spin30 (a := 1) (b := 1) (c := 2) (d := 2) (tangentCondition_spin30 (a := 0) (b := 1) (c := 1) (d := 2) (tangentsA2B330))
  · exact tangentCondition_swap30 (tangentCondition_spin30 (a := 0) (b := 0) (c := 1) (d := 1) (tangentsA1B230))
  · exact tangentCondition_swap30 (tangentCondition_spin30 (a := 0) (b := 1) (c := 1) (d := 1) (tangentsA2B230))
  · exact tangentCondition_swap30 (tangentCondition_spin30 (a := 0) (b := 2) (c := 1) (d := 1) (tangentsA3B230))
  · exact tangentCondition_swap30 (tangentCondition_spin30 (a := 1) (b := 0) (c := 1) (d := 1) (tangentCondition_spin30 (a := 0) (b := 0) (c := 0) (d := 1) (tangentsA1A230)))
  · exact (ne rfl).elim
  · exact tangentCondition_spin30 (a := 1) (b := 1) (c := 1) (d := 2) (tangentCondition_spin30 (a := 0) (b := 1) (c := 0) (d := 2) (tangentsA2A330))
  · exact tangentCondition_spin30 (a := 1) (b := 2) (c := 2) (d := 0) (tangentCondition_spin30 (a := 0) (b := 2) (c := 1) (d := 0) (tangentsA3B130))
  · exact tangentCondition_spin30 (a := 1) (b := 2) (c := 2) (d := 1) (tangentCondition_spin30 (a := 0) (b := 2) (c := 1) (d := 1) (tangentsA3B230))
  · exact tangentCondition_spin30 (a := 1) (b := 2) (c := 2) (d := 2) (tangentCondition_spin30 (a := 0) (b := 2) (c := 1) (d := 2) (tangentsA3B330))
  · exact tangentCondition_swap30 (tangentCondition_spin30 (a := 0) (b := 0) (c := 1) (d := 2) (tangentsA1B330))
  · exact tangentCondition_swap30 (tangentCondition_spin30 (a := 0) (b := 1) (c := 1) (d := 2) (tangentsA2B330))
  · exact tangentCondition_swap30 (tangentCondition_spin30 (a := 0) (b := 2) (c := 1) (d := 2) (tangentsA3B330))
  · exact tangentCondition_swap30 (tangentCondition_spin30 (a := 1) (b := 0) (c := 1) (d := 2) (tangentCondition_spin30 (a := 0) (b := 0) (c := 0) (d := 2) (tangentsA1A330)))
  · exact tangentCondition_swap30 (tangentCondition_spin30 (a := 1) (b := 1) (c := 1) (d := 2) (tangentCondition_spin30 (a := 0) (b := 1) (c := 0) (d := 2) (tangentsA2A330)))
  · exact (ne rfl).elim

theorem allArcsStart30 (a b : Fin 3) :
    embedFlat30 (flatArc30 a b 0) = embedFlat30 (flatVertex30 (firstVertex30 a)) := by
  fin_cases a <;> fin_cases b
  · exact arcA1Endpoint030
  · exact arcA2Endpoint030
  · exact arcA3Endpoint030
  · exact arcB1Endpoint030
  · exact arcB2Endpoint030
  · exact arcB3Endpoint030
  · exact arcC1Endpoint030
  · exact arcC2Endpoint030
  · exact arcC3Endpoint030

theorem allArcsFinish30 (a b : Fin 3) :
    embedFlat30 (flatArc30 a b 1) = embedFlat30 (flatVertex30 (lastVertex30 b)) := by
  fin_cases a <;> fin_cases b
  · exact arcA1Endpoint130
  · exact arcA2Endpoint130
  · exact arcA3Endpoint130
  · exact arcB1Endpoint130
  · exact arcB2Endpoint130
  · exact arcB3Endpoint130
  · exact arcC1Endpoint130
  · exact arcC2Endpoint130
  · exact arcC3Endpoint130

theorem allArcsRegularFlat30 (a b : Fin 3) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, deriv (flatArc30 a b) t ≠ 0 := by
  fin_cases a <;> fin_cases b
  · exact fun _ h => arcA1RegularFlat30 h
  · exact fun _ h => arcA2RegularFlat30 h
  · exact fun _ h => arcA3RegularFlat30 h
  · exact fun _ h => arcB1RegularFlat30 h
  · exact fun _ h => arcB2RegularFlat30 h
  · exact fun _ h => arcB3RegularFlat30 h
  · exact fun _ h => arcC1RegularFlat30 h
  · exact fun _ h => arcC2RegularFlat30 h
  · exact fun _ h => arcC3RegularFlat30 h

theorem allArcsSimple30 (a b : Fin 3) :
    Set.InjOn (fun t => embedFlat30 (flatArc30 a b t)) (Set.Icc (0:ℝ) 1) := by
  fin_cases a <;> fin_cases b
  · exact arcA1Simple30
  · exact arcA2Simple30
  · exact arcA3Simple30
  · exact arcB1Simple30
  · exact arcB2Simple30
  · exact arcB3Simple30
  · exact arcC1Simple30
  · exact arcC2Simple30
  · exact arcC3Simple30

def bipartiteEdge30 : Fin 9 ≃ Fin 3 × Fin 3 := (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin (3*3)).symm

noncomputable def torusVertex30 (i : Fin 6) : P30 := embedFlat30 (flatVertex30 i)

def torusStart30 (i : Fin 9) : Fin 6 := firstVertex30 (bipartiteEdge30 i).1
def torusFinish30 (i : Fin 9) : Fin 6 := lastVertex30 (bipartiteEdge30 i).2

noncomputable def torusArc30 (i : Fin 9) (t : ℝ) : P30 :=
  let e := bipartiteEdge30 i
  embedFlat30 (flatArc30 e.1 e.2 t)

theorem torusDrawing30 : drawing30 torusVertex30 torusStart30 torusFinish30 torusArc30 := by
  refine ⟨flatVerticesInjective30,?_,?_,?_,?_⟩
  · intro i
    change (bipartiteEdge30 i).1.val < (bipartiteEdge30 i).2.val + 3
    omega
  · intro i j h
    apply bipartiteEdge30.injective
    apply Prod.ext <;> apply Fin.ext
    · have h1 := congrArg (fun z : Fin 6 × Fin 6 => z.1.val) h
      exact h1
    · have h2 := congrArg (fun z : Fin 6 × Fin 6 => z.2.val) h
      change (bipartiteEdge30 i).2.val+3 = (bipartiteEdge30 j).2.val+3 at h2
      omega
  · intro i
    let e := bipartiteEdge30 i
    refine ⟨allArcsStart30 e.1 e.2,allArcsFinish30 e.1 e.2,
      arcSmooth30 e.1 e.2,allArcsSimple30 e.1 e.2,?_,fun t ht v => allArcsAvoidVertices30 e.1 e.2 v ht⟩
    intro t ht zero
    have flatZero := flatParallelTransfer30 (flatArcsSmooth30 e.1 e.2)
      (flatArcsSmooth30 e.1 e.2) (t := t) (u := t) (factor := 0) rfl
      (by change deriv (torusArc30 i) t = 0 • deriv (torusArc30 i) t; simpa using zero)
    exact allArcsRegularFlat30 e.1 e.2 t ht (by simpa using flatZero)
  · intro i j ne
    let u := bipartiteEdge30 i
    let v := bipartiteEdge30 j
    have ij : (u.1,u.2) ≠ (v.1,v.2) := fun h => ne (bipartiteEdge30.injective h)
    refine ⟨allPairsMeet30 u.1 u.2 v.1 v.2 ij,?_⟩
    intro t ht s hs meet factor parallel
    have plane := flatParallelTransfer30 (flatArcsSmooth30 u.1 u.2)
      (flatArcsSmooth30 v.1 v.2) meet parallel
    exact allArcTangents30 u.1 u.2 v.1 v.2 ij ht hs meet (wedge_parallel30 _ _ _ plane)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have bound := h 1 6 9 torusVertex30 torusStart30 torusFinish30 torusArc30 torusDrawing30
    (fun _ => embedFlat_onSurface30 _) (fun _ _ _ => embedFlat_onSurface30 _)
  omega
