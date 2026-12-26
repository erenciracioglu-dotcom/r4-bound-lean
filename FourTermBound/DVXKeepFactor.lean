module

public import FourTermBound.DVXKeepPath
public import FourTermBound.DVXRowFactor
public import FourTermBound.DVXLongCommon

@[expose] public section

/-!
# The factor of one row on the box of the kept variables

Written by Claude (step C4 for `SampleContacts`; DS section 2: "Declare every
parameter axis with log T_i < R^500 short, writing the short variables as z
and the others as v ... specialize all z to one value by averaging ... This
yields DH (3) on the homogeneous coefficients in the variables v"). This is
`common_factor` for an arbitrary choice of the kept variables: a renaming
`σ` of the parameter variables brings `m` kept variables to the front and
`m'` frozen ones to the back. The factor lives on the box of the kept
variables of the whole progression and holds for every value of the frozen
ones.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX
open DN DN.LiftLaw DP DT Cubes Cubes.Count DH

section general
variable {n m : ℕ}

/-- The displacement in `m + m'` variables of a step `s * y` in the kept
variables. -/
def keepShift (m' : ℕ) (s : ℤ) (y : Pt m) : Pt (m + m') :=
  Fin.append (fun t => s * y t) (0 : Pt m')

lemma append_point_keep {m' : ℕ} (W : Progressions m) (w₀ : Pt m') (y : Pt m) :
    Fin.append (W.point y) w₀ = Fin.append W.base w₀ + keepShift m' (W.step:ℤ) y := by
  funext t
  cases t using Fin.addCases with
  | left t =>
    rw [Pi.add_apply,Fin.append_left,Fin.append_left]
    show W.base t + (W.step:ℤ) * y t = W.base t + Fin.append (fun t => (W.step:ℤ) * y t)
      (0 : Pt m') (Fin.castAdd m' t)
    rw [Fin.append_left]
  | right t =>
    rw [Pi.add_apply,Fin.append_right,Fin.append_right]
    show w₀ t = w₀ t + Fin.append (fun t => (W.step:ℤ) * y t)
      (0 : Pt m') (Fin.natAdd m t)
    rw [Fin.append_right,Pi.zero_apply,add_zero]

lemma keepShift_neg (m' : ℕ) (s : ℤ) (y : Pt m) :
    keepShift m' s (-y) = -keepShift m' s y := by
  funext t
  cases t using Fin.addCases with
  | left t =>
    show Fin.append (fun t => s * (-y) t) (0 : Pt m') (Fin.castAdd m' t) =
      -Fin.append (fun t => s * y t) (0 : Pt m') (Fin.castAdd m' t)
    rw [Fin.append_left,Fin.append_left,Pi.neg_apply,mul_neg]
  | right t =>
    show Fin.append (fun t => s * (-y) t) (0 : Pt m') (Fin.natAdd m t) =
      -Fin.append (fun t => s * y t) (0 : Pt m') (Fin.natAdd m t)
    rw [Fin.append_right,Fin.append_right,Pi.zero_apply,neg_zero]

lemma keepShift_zero (m' : ℕ) (s : ℤ) : keepShift (m:=m) m' s 0 = 0 := by
  funext t
  cases t using Fin.addCases with
  | left t =>
    show Fin.append (fun t => s * (0 : Pt m) t) (0 : Pt m') (Fin.castAdd m' t) = 0
    rw [Fin.append_left,Pi.zero_apply,mul_zero]
  | right t =>
    show Fin.append (fun t => s * (0 : Pt m) t) (0 : Pt m') (Fin.natAdd m t) = 0
    rw [Fin.append_right,Pi.zero_apply]

lemma keepShift_mul (m' : ℕ) (s : ℤ) (q : ℕ) (y : Pt m) :
    keepShift m' (s * q) y = keepShift m' s ((q:ℤ) • y) := by
  funext t
  cases t using Fin.addCases with
  | left t =>
    show Fin.append (fun t => s * q * y t) (0 : Pt m') (Fin.castAdd m' t) =
      Fin.append (fun t => s * ((q:ℤ) • y) t) (0 : Pt m') (Fin.castAdd m' t)
    rw [Fin.append_left,Fin.append_left,Pi.smul_apply,smul_eq_mul,mul_assoc]
  | right t =>
    show Fin.append (fun t => s * q * y t) (0 : Pt m') (Fin.natAdd m t) =
      Fin.append (fun t => s * ((q:ℤ) • y) t) (0 : Pt m') (Fin.natAdd m t)
    rw [Fin.append_right,Fin.append_right]

/-- The slopes of the kept path of a progression whose step is `q` times that
of another are the slopes of the other read at the multiples of `q`. -/
lemma keepPath_motion {m' : ℕ} (Φ : AffSite n (m + m')) (W' W : Progressions m)
    (w' w₀ : Pt m') (q : ℕ) (hq : W'.step = W.step * q) (y : Pt m) :
    DI.Sample.motion (keepPath Φ W' w').1 y =
      DI.Sample.motion (keepPath Φ W w₀).1 ((q:ℤ) • y) := by
  funext i
  show ∑ j, y j * ((W'.step:ℤ) * Φ.col i (Fin.castAdd m' j)) =
    ∑ j, ((q:ℤ) • y) j * ((W.step:ℤ) * Φ.col i (Fin.castAdd m' j))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hq,Nat.cast_mul,Pi.smul_apply,smul_eq_mul]
  ring

/-- The principal part of the kept orbit of a progression whose step is `q`
times that of another is that of the other read at the multiples of `q`. -/
lemma keepOrbit_principal {m' d' k' : ℕ} (g : Orbit (m + m') d' k')
    (W' W : Progressions m) (w' w₀ : Pt m') (q : ℕ)
    (hq : W'.step = W.step * q) (y : Pt m) :
    DH.principal (keepOrbit g W' w') y =
      DH.principal (keepOrbit g W w₀) ((q:ℤ) • y) := by
  have hδ : keepShift m' (W'.step:ℤ) y = keepShift m' (W.step:ℤ) ((q:ℤ) • y) := by
    rw [hq,Nat.cast_mul,keepShift_mul]
  have e1 : Fin.append (W'.point y) w' =
      Fin.append W'.base w' + keepShift m' (W.step:ℤ) ((q:ℤ) • y) := by
    rw [append_point_keep W' w' y,hδ]
  have e2 : Fin.append (W'.point (-y)) w' =
      Fin.append W'.base w' - keepShift m' (W.step:ℤ) ((q:ℤ) • y) := by
    rw [append_point_keep W' w' (-y),keepShift_neg,hδ,sub_eq_add_neg]
  have e3 : Fin.append (W'.point 0) w' = Fin.append W'.base w' := by
    rw [append_point_keep W' w' 0,keepShift_zero,add_zero]
  have e4 : Fin.append (W.point ((q:ℤ) • y)) w₀ =
      Fin.append W.base w₀ + keepShift m' (W.step:ℤ) ((q:ℤ) • y) :=
    append_point_keep W w₀ ((q:ℤ) • y)
  have e5 : Fin.append (W.point (-((q:ℤ) • y))) w₀ =
      Fin.append W.base w₀ - keepShift m' (W.step:ℤ) ((q:ℤ) • y) := by
    rw [append_point_keep W w₀ (-((q:ℤ) • y)),keepShift_neg,sub_eq_add_neg]
  have e6 : Fin.append (W.point 0) w₀ = Fin.append W.base w₀ := by
    rw [append_point_keep W w₀ 0,keepShift_zero,add_zero]
  refine Prod.ext ?_ ?_
  · funext j
    show g.X (Fin.append (W'.point y) w') j - g.X (Fin.append (W'.point 0) w') j =
      g.X (Fin.append (W.point ((q:ℤ) • y)) w₀) j - g.X (Fin.append (W.point 0) w₀) j
    rw [e1,e3,e4,e6]
    exact aff_base (g.aff j) _ _ _
  · funext j
    show (g.Z (Fin.append (W'.point y) w') j + g.Z (Fin.append (W'.point (-y)) w') j)/2 -
        g.Z (Fin.append (W'.point 0) w') j =
      (g.Z (Fin.append (W.point ((q:ℤ) • y)) w₀) j +
        g.Z (Fin.append (W.point (-((q:ℤ) • y))) w₀) j)/2 -
        g.Z (Fin.append (W.point 0) w₀) j
    rw [e1,e2,e3,e4,e5,e6]
    exact high_base (g.quad j) _ _ _

end general

variable {p d C : ℕ} {w t δ b : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

section chart
variable {A : Chart p w U}

/-- The site map of a sample as an integer affine map. -/
def siteOf (R : Spatial A) : AffSite I.n A.total := ⟨R.base,R.col⟩

/-- A term with a noticeable mean against a vertical mode on a piece of a plan
has, for every choice of kept variables with long sides, a factor of one of
its characters on the box of the kept variables of the whole progression, for
every value of the frozen variables. -/
theorem piece_factor_keep {b₂ L : ℝ} {N d' k' q M m m' : ℕ} (R : Spatial A)
    (σ : Fin (m + m') ≃ Fin A.total) (V : Progressions A.total) (Q : Parts.Plan V q M)
    (x : Fin A.total → ℕ) (H₁ : DG.Term I.n) (F : Test d' k') (u : Pt k')
    (T₁ : Vec d' → ℂ) (g : Orbit A.total d' k')
    (hb : 100 ≤ b₂) (hJ : (m:ℝ) ≤ b₂^290)
    (hhalf : ∀ j : Fin m, N ≤ 2 * (Q.group (σ (Fin.castAdd m' j))).len)
    (hl : b₂^200000 ≤ log N)
    (hf : Data F b₂) (ht : DJ.Mode F (b₂^2) u T₁) (hh : Data H₁.F (b₂^289))
    (he : exp (-(2*b₂^289)) ≤
      ‖cavg (Q.piece x).support
        (fun z => H₁.value (R.site z) * DJ.modeValue g u T₁ z)‖)
    (hLL : Pairs.rowLevel b₂ ≤ L)
    (hLs : exp (Pairs.rowLevel b₂) * (q:ℝ)^2 ≤ exp L)
    (hLm : (m:ℝ) * (2 * (M:ℝ)^4) * exp (Pairs.rowLevel b₂) ≤ exp L)
    (hLq : 2 * (m:ℝ)^2 * (2 * (M:ℝ)^4)^2 * exp (Pairs.rowLevel b₂) ≤ exp L) :
    ∃ v : Pt 1, smallRow v (exp (10*b₂^290)) ∧ ∀ w₀ : Pt m',
      Nonempty ((ScalarPartner.character H₁.F.G v H₁.g).Factor u F.G
        (Groups.head (restrict V σ)).box L
        (keepPath ((siteOf R).perm σ) (Groups.head (restrict V σ)) w₀)
        (keepOrbit (permOrbit g σ) (Groups.head (restrict V σ)) w₀)) := by
  have hre : cavg (Q.piece x).support
        (fun z => H₁.value (R.site z) * DJ.modeValue g u T₁ z) =
      cavg (restrict (Q.piece x) σ).support
        (fun z => H₁.value (((siteOf R).perm σ).eval z) *
          DJ.modeValue (permOrbit g σ) u T₁ z) := by
    rw [cavg_restrict (Q.piece x) σ]
    refine cavg.congr fun z _ => ?_
    rw [AffSite.eval_perm]
    rfl
  rw [hre] at he
  obtain ⟨w',-,hle⟩ := keep_restrict ((siteOf R).perm σ) (restrict (Q.piece x) σ) H₁
    (DJ.modeValue (permOrbit g σ) u T₁)
  have hprobe : exp (-(2*b₂^289)) ≤
      ‖DG.probeAverage (Groups.head (restrict (Q.piece x) σ)).box H₁.value
        (keepPath ((siteOf R).perm σ) (Groups.head (restrict (Q.piece x) σ)) w')
        (DJ.modeValue (keepOrbit (permOrbit g σ)
          (Groups.head (restrict (Q.piece x) σ)) w') u T₁)‖ := by
    rw [modeValue_keepOrbit]
    exact he.trans hle
  obtain ⟨v,hv,⟨F'⟩⟩ := DH.term_factor_long
    (J := (Groups.head (restrict (Q.piece x) σ)).box) hb hJ hhalf hl F u T₁
    (keepOrbit (permOrbit g σ) (Groups.head (restrict (Q.piece x) σ)) w') H₁
    (keepPath ((siteOf R).perm σ) (Groups.head (restrict (Q.piece x) σ)) w')
    hf ht hh hprobe
  have h100 : (100:ℝ) ≤ log N :=
    (hb.trans (le_self_pow₀ (by linarith only [hb]) (by norm_num))).trans hl
  have hN0 : (0:ℝ) < (N:ℝ) := by
    by_contra hc
    have hz : (N:ℝ) = 0 := le_antisymm (not_lt.mp hc) (Nat.cast_nonneg N)
    rw [hz,Real.log_zero] at h100
    linarith only [h100]
  have hN4 : 4 ≤ N := by
    have h1 := Real.log_le_sub_one_of_pos hN0
    have h2 : (4:ℝ) ≤ (N:ℝ) := by linarith only [h1,h100]
    exact_mod_cast h2
  have hratio : ∀ j, ((Groups.head (restrict V σ)).len j:ℝ) ≤
      2 * (M:ℝ)^4 * (((Groups.head (restrict (Q.piece x) σ)).len j:ℝ) - 1) := by
    intro j
    have h1 : (V.len (σ (Fin.castAdd m' j)):ℝ) ≤
        (M:ℝ)^4 * ((Q.group (σ (Fin.castAdd m' j))).len:ℝ) := by
      exact_mod_cast (Q.group (σ (Fin.castAdd m' j))).length
    have h2 : (2:ℝ) ≤ ((Q.group (σ (Fin.castAdd m' j))).len:ℝ) := by
      have h3 := hhalf j
      have h4 : 2 ≤ (Q.group (σ (Fin.castAdd m' j))).len := by omega
      exact_mod_cast h4
    have h3 : (0:ℝ) ≤ (M:ℝ)^4 := by positivity
    show (V.len (σ (Fin.castAdd m' j)):ℝ) ≤
      2 * (M:ℝ)^4 * (((Q.group (σ (Fin.castAdd m' j))).len:ℝ) - 1)
    calc (V.len (σ (Fin.castAdd m' j)):ℝ)
        ≤ (M:ℝ)^4 * ((Q.group (σ (Fin.castAdd m' j))).len:ℝ) := h1
      _ ≤ (M:ℝ)^4 * (2 * (((Q.group (σ (Fin.castAdd m' j))).len:ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (by linarith only [h2]) h3
      _ = 2 * (M:ℝ)^4 * (((Q.group (σ (Fin.castAdd m' j))).len:ℝ) - 1) := by ring
  refine ⟨v,hv,fun w₀ => ?_⟩
  exact factor_rescale (m := m) (ScalarPartner.character H₁.F.G v H₁.g) u F.G
    (H' := (Groups.head (restrict (Q.piece x) σ)).len)
    (H := (Groups.head (restrict V σ)).len)
    (Groups.head (restrict (Q.piece x) σ)).nonempty (Groups.head (restrict V σ)).nonempty
    (P' := keepPath ((siteOf R).perm σ) (Groups.head (restrict (Q.piece x) σ)) w')
    (P := keepPath ((siteOf R).perm σ) (Groups.head (restrict V σ)) w₀)
    (g' := keepOrbit (permOrbit g σ) (Groups.head (restrict (Q.piece x) σ)) w')
    (g := keepOrbit (permOrbit g σ) (Groups.head (restrict V σ)) w₀)
    Q.step (by positivity)
    (fun y => keepPath_motion ((siteOf R).perm σ) (Groups.head (restrict (Q.piece x) σ))
      (Groups.head (restrict V σ)) w' w₀ q rfl y)
    (fun y => keepOrbit_principal (permOrbit g σ) (Groups.head (restrict (Q.piece x) σ))
      (Groups.head (restrict V σ)) w' w₀ q rfl y)
    hratio hLL hLs hLm hLq F'

/-- DS section 2 for one row, on the box of the kept variables. There are a
counted list of terms on the sites, each with a modulus, and one nonnegative
function `u₀` with small mean, such that for every sample, every slice and
every vertical mode of a test along an orbit on the parameter variables whose
mean against the given function along the sample exceeds `u₀`: one term of
the list has, for every plan with its modulus whose mesh is fine enough and
for every renaming `σ` that brings `m` kept variables to the front, a factor
of one of its characters for that row on the box of the kept variables of
the slice, for every value of the `m'` frozen variables. The conditions: the
budget `b₂` dominates the data, the kept sides of the pieces are long, and
the level `L` pays for the modulus and the mesh. -/
def KeptFactors (Q₀ : Rule (Drawn A)) (b : ℝ) (g₁ : Pt I.n → ℂ) : Prop :=
  ∃ (n : ℕ) (H : Fin n → DG.Term I.n) (q : Fin n → ℕ) (u₀ : Drawn A → ℝ),
    (n:ℝ) ≤ exp (b^10000) ∧
    (∀ i, Data (H i).F (4*(b^49)^185) ∧ 0 < q i ∧ (q i:ℝ) ≤ exp (b^10000)) ∧
    (∀ R ∈ Q₀.nodes, 0 ≤ u₀ R) ∧
    Q₀.apply u₀ ≤ exp (-(b^2)) ∧
    ∀ R ∈ Q₀.nodes,
    ∀ V : Progressions A.total, DI.Slice b A.box V →
    ∀ (d' k' : ℕ) (F : Test d' k') (u : Pt k') (T₁ : Vec d' → ℂ)
      (g : Orbit A.total d' k'),
      BillTest A.total b (DJ.modeValue g u T₁) →
      u₀ R < ‖cavg V.support (fun z => g₁ (R.R.site z) * DJ.modeValue g u T₁ z)‖ →
      ∃ i, ∀ (M : ℕ) (Q : Parts.Plan V (q i) M) (b₂ L : ℝ) (N m m' : ℕ)
        (σ : Fin (m + m') ≃ Fin A.total),
        (A.total:ℝ)/M + exp (b^10000) * (16 * A.total / M) <
          (‖cavg V.support (fun z => g₁ (R.R.site z) * DJ.modeValue g u T₁ z)‖ - u₀ R) /
            exp (b^10000) →
        100 ≤ b₂ → (m:ℝ) ≤ b₂^290 →
        (∀ j : Fin m, N ≤ 2 * (Q.group (σ (Fin.castAdd m' j))).len) →
        b₂^200000 ≤ log N →
        Data F b₂ → DJ.Mode F (b₂^2) u T₁ → 4*(b^49)^185 ≤ b₂^289 →
        exp (-(2*b₂^289)) ≤
          (‖cavg V.support (fun z => g₁ (R.R.site z) * DJ.modeValue g u T₁ z)‖ - u₀ R) /
              exp (b^10000) -
            (A.total:ℝ)/M -
            exp (b^10000) * (16 * A.total / M) →
        Pairs.rowLevel b₂ ≤ L →
        exp (Pairs.rowLevel b₂) * (q i:ℝ)^2 ≤ exp L →
        (m:ℝ) * (2 * (M:ℝ)^4) * exp (Pairs.rowLevel b₂) ≤ exp L →
        2 * (m:ℝ)^2 * (2 * (M:ℝ)^4)^2 * exp (Pairs.rowLevel b₂) ≤ exp L →
        ∃ v : Pt 1, smallRow v (exp (10*b₂^290)) ∧ ∀ w₀ : Pt m',
          Nonempty ((ScalarPartner.character (H i).F.G v (H i).g).Factor u F.G
            (Groups.head (restrict V σ)).box L
            (keepPath ((siteOf R.R).perm σ) (Groups.head (restrict V σ)) w₀)
            (keepOrbit (permOrbit g σ) (Groups.head (restrict V σ)) w₀))

theorem kept_factor_chart {Q₀ : Rule (Drawn A)} {g₁ : Pt I.n → ℂ}
    (h : PiecePartners Q₀ b g₁) : KeptFactors Q₀ b g₁ := by
  obtain ⟨n,k,F₀,o,q,u₀,hn,hdat,hu0,hu,hs⟩ := h
  refine ⟨n,fun i => ⟨k i,F₀ i,o i⟩,q,u₀,hn,hdat,hu0,hu,?_⟩
  intro R hR V hV d' k' F u T₁ g hχ hpos
  obtain ⟨i,hi⟩ := hs R hR V hV _ hχ hpos
  refine ⟨i,fun M Q b₂ L N m m' σ hloss hb2 hJ hhalf hl hF hT hdata hbig
    hLL hLs hLm hLq => ?_⟩
  obtain ⟨x,-,hfin⟩ := hi M Q hloss
  exact piece_factor_keep R.R σ V Q x ⟨k i,F₀ i,o i⟩ F u T₁ g hb2 hJ hhalf hl hF hT
    ((hdat i).1.increase hdata) (hbig.trans hfin) hLL hLs hLm hLq

end chart

section atlas
variable (S : Atlas p w U) (call : Call p C δ w t I f U) (y : Center U)

/-- DS section 2 for one row on the box of the kept variables, for the actual
sampling rule. -/
theorem kept_factor (hb : budget p w ≤ b) (hE : b^10000 ≤ E p)
    (g₁ : Pt I.n → ℂ) (hg : ∀ x ∈ I.sites, ‖g₁ x‖ ≤ 1) :
    KeptFactors (A := (S.actualDensities call).atlas y) (S.draw call y) b g₁ :=
  kept_factor_chart (partner_piece S call y hb hE g₁ hg)

end atlas

end DX
end FourTerm
