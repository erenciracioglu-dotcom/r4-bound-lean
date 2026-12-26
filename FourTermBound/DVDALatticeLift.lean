module

public import FourTermBound.DVDACyclicAxes
public import FourTermBound.DVDALatticeBox

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DA.Lattice
open DD.Binary
variable {d k m n q : ℕ} {u v : Pt k} {p p' : Pt (d+1)}
  {Y : Fin k → Pt n} {ω : Fin k → ℝ} {F : Pt n → ℝ → Prop}
  {w r s : ℝ} {θ : Fin d → ℝ}

open ShiftRoth
variable [NeZero q] {Γ : Finset (CharG (ZMod q))}

def Reads (Γ : Finset (CharG (ZMod q))) (θ : Fin Γ.card → ℝ) :=
  ∀ i (z : ℤ), list Γ i z = wave ((z:ℝ)*θ i)

variable {c : Fin Γ.card → ℝ}

lemma reading (Γ : Finset (CharG (ZMod q))) : ∃ c, Reads Γ c := by
  choose c hc using fun i => slope (list Γ i)
  exact ⟨c,hc⟩

def rep (θ : Fin d → ℝ) (x : ZMod q) : Pt (d+1) :=
  Fin.cons (x.val:ℤ) (fun i => nearest (x.val*θ i))

lemma rep_inj (θ : Fin d → ℝ) : Function.Injective (rep (q:=q) θ) := by
  intro x y he
  have hh := congrFun he 0
  simp only [rep,Fin.cons_zero,Int.ofNat_inj] at hh
  exact ZMod.val_injective _ hh

lemma Reads.fits (h : Reads Γ c) {x : ZMod q} (hx : x ∈ ball Γ w) :
    Fits q c w (rep c x) 1 := by
  constructor
  · simp only [rep,Fin.cons_zero,Int.cast_natCast,Nat.abs_cast,one_mul]
    exact_mod_cast x.val_lt.le
  intro i
  have hχ := h i (x.val:ℤ)
  rw [Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_natCast] at hχ
  have he := mem_ball.mp hx _ (listed Γ i)
  rw [hχ] at he
  simp only [defect,rep,Fin.cons_zero,Fin.cons_succ,Int.cast_natCast,one_mul]
  change |residual ((x.val:ℝ)*c i)| ≤ w
  linarith only [(wave.lower _).trans he,abs_nonneg (residual ((x.val:ℝ)*c i))]

lemma Reads.into (h : Reads Γ c) {z : Pt (Γ.card+1)}
    (hz : Fits q c w z (1/8)) : (z 0:ZMod q) ∈ ball Γ w := by
  apply mem_ball.mpr
  intro χ hχ
  obtain ⟨i,rfl⟩ := cover Γ χ hχ
  rw [h]
  have he := wave.upper (defect c z i)
  rw [defect,wave.sub,wave.integer,map_one,mul_one] at he
  exact he.trans (by have hi := hz.2 i; unfold defect at hi; linarith only [hi])

lemma short_zero {z : ℤ} (hs : |(z:ℝ)| < q) (he : (z:ZMod q) = 0) : z = 0 := by
  obtain ⟨a,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
  rw [Int.cast_mul,abs_mul,Int.cast_natCast,Nat.abs_cast] at hs
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have ha := small_int (z:=a) (lt_of_mul_lt_mul_left (by rwa [mul_one]) hq.le)
  rw [ha,mul_zero]

lemma inject (hw : w ≤ 1) (hp : Fits q θ w p (1/8)) (hp' : Fits q θ w p' (1/8))
    (he : (p 0:ZMod q) = p' 0) : p = p' := by
  have ht := fits_sub hp hp'
  apply sub_eq_zero.mp
  apply unique hw (by norm_num) (by norm_num) ht
  apply short_zero (q:=q)
  · have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    linarith only [ht.1,hq]
  rw [Pi.sub_apply,Int.cast_sub,he,sub_self]

lemma Reads.volume (h : Reads Γ c) (hw : Reg Γ w) :
    ∃ (k : ℕ) (Y : Fin k → Pt (Γ.card+1)) (ω : Fin k → ℝ),
    Free (Fits q c w) Y ω ∧ size (ball Γ w)*(∏ i, ω i) ≤ 4^k := by
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hp : 0 < 1/(q:ℝ) := by positivity
  have hs : Diameter (Fits q c w) ((ball Γ w).image (rep c)) 2 := by
    intro x hx y hy
    obtain ⟨x₀,hx₀,rfl⟩ := mem_image.mp hx
    obtain ⟨y₀,hy₀,rfl⟩ := mem_image.mp hy
    simpa only [one_add_one_eq_two] using fits_sub (h.fits hx₀) (h.fits hy₀)
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (2/(1/(q:ℝ))) (by norm_num : (1:ℝ) < 2)
  obtain ⟨k,Y,ω,hf,hv⟩ := recurse (halves _ _ _) (discrete hq c hw.cap)
    (hw.ne.image _) hs (by norm_num) ((div_lt_iff₀ hp).mp hl)
  rw [card_image_of_injective _ (rep_inj c),show (2:ℝ)*2 = 4 by norm_num] at hv
  exact ⟨k,Y,ω,hf,hv⟩

end DA.Lattice
end FourTerm
