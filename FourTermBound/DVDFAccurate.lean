module

public import FourTermBound.DVDFShiftRoom

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace DF.Residues
variable {β : Type} [DecidableEq β] {n m D q r : ℕ} {x z p o : Pt n}
  {t u s : Finset β} {i : β} {w y : β → Pt n} {L : β → ℕ} {B b : ℝ}

open Tensor Tensor.Peel DE.Branch DI DI.Sample
variable {V : Progressions n} {a d : Pt n → ℝ} {l c v : ℝ}

attribute [local irreducible] npowRec

open DI.Sample
variable [Fintype β] {U : Fin n → ℕ} {S : Progressions m} {M : Finset ℕ}
  {φ : Slopes n m → Pt n → ℝ}


variable {I J : Box} {N : ℕ} {W : Progressions I.n} {T : Progressions J.n}
  {A : Fin I.n → ℕ} {f e : Pt I.n → ℝ}

variable {H k : ℕ} {ε : ℝ}

lemma site_close (h : Wide n m U V B) (hf : Family L B) :
    Close (sites n L) (uniform V.box.sites) (observation L) (3*⌊B^17⌋₊)
      (exp (-(3*B^19))) := by
  apply close_uniform (F:=fun i => cube n (L i)) ⟨0,V.box.origin⟩
    (fun x y i => fixed_sum (L i) x y)
    (fun i x => rems_mem (hf.pos i) x) (fun _ _ hx => fixed hx)
  intro t ht w hw
  obtain ⟨x,hx,he⟩ := hf.small hw
  have hp : 0 ≤ drift B := (exp_pos _).le
  have hh := near_box (I:=V.box) (y:=x) hp (drift_small h.large)
    (fun i => small_motion h.large (h.root i) (hf.many h.large ht) hx i)
  exact ⟨x,raise hh ((le_add_of_nonneg_left (by positivity :
    0 ≤ 4*drift B*((n:ℝ)*m))).trans (drift_total h)),he⟩

lemma path_close (h : Wide n m U V B) (hf : Family L B) :
    Close (paths n m L) (uniform (choices m U ×ˢ V.box.sites))
      (fun A i => reduce (L i) A) (3*⌊B^17⌋₊) (exp (-(3*B^19))) := by
  apply close_uniform (F:=fun i => roads n m (L i))
    ⟨(0,0),mem_product.mpr ⟨stopped _ _,V.box.origin⟩⟩
    (fun A Y i => fixed_path (L i) A Y)
    (fun i A => reduce_mem (hf.pos i) A) (fun _ _ hx => fixed_road hx)
  intro t ht w hw
  obtain ⟨A,hA,he⟩ := hf.small_path hw
  have hp : 0 ≤ drift B := (exp_pos _).le
  obtain ⟨h1,h2⟩ := mem_product.mp hA
  have hh := near_path (I:=V.box) (A:=A) (U:=U) hp (drift_small h.large)
    (fun i j => small_motion h.large (h.slope i) (hf.many h.large ht)
      (Fintype.mem_piFinset.mp h1 i) j)
    (fun i => small_motion h.large (h.root i) (hf.many h.large ht) h2 i)
  exact ⟨A,raise hh (drift_total h),he⟩


end DF.Residues
end FourTerm
