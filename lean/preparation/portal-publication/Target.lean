import Mathlib.Topology.Instances.Real.Lemmas

abbrev MVPlane := ℝ × ℝ
abbrev MVType := Fin 3
abbrev MVEdge := MVPlane × MVPlane

/-- A closed polygon, with vertices in traversal order, and its virtual crossing labels. -/
structure MVDiagram where
  vertices : List MVPlane
  label : MVPlane → Option MVType

def mvPathEdges (vertices : List MVPlane) : List MVEdge :=
  vertices.zip vertices.tail

def mvClosedEdges (vertices : List MVPlane) : List MVEdge :=
  mvPathEdges (vertices ++ vertices.take 1)

def mvInterpolate (edge : MVEdge) (t : ℝ) : MVPlane :=
  ((1 - t) * edge.1.1 + t * edge.2.1, (1 - t) * edge.1.2 + t * edge.2.2)

def mvInterior (edge : MVEdge) (p : MVPlane) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ mvInterpolate edge t = p

def mvTrace (edges : List MVEdge) : Set MVPlane :=
  {p | ∃ edge ∈ edges, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ mvInterpolate edge t = p}

def mvDoublePoint (edges : List MVEdge) (p : MVPlane) : Prop :=
  ∃ e ∈ edges, ∃ f ∈ edges, e ≠ f ∧ mvInterior e p ∧ mvInterior f p

def mvDet (e f : MVEdge) : ℝ :=
  (e.2.1 - e.1.1) * (f.2.2 - f.1.2) - (e.2.2 - e.1.2) * (f.2.1 - f.1.1)

/-- Only transverse double points of edge interiors carry labels. -/
def MVDiagram.Valid (d : MVDiagram) : Prop :=
  let edges := mvClosedEdges d.vertices
  3 ≤ d.vertices.length ∧ d.vertices.Nodup ∧
    (∀ p ∈ d.vertices, ∀ e ∈ edges, ¬ mvInterior e p) ∧
    (∀ e ∈ edges, ∀ f ∈ edges, e ≠ f → ∀ p, mvInterior e p → mvInterior f p →
      mvDet e f ≠ 0 ∧ ∀ g ∈ edges, mvInterior g p → g = e ∨ g = f) ∧
    ∀ p, (∃ color, d.label p = some color) ↔ mvDoublePoint edges p

/-- Reparametrization, subdivision and planar ambient isotopy preserve the marked trace. -/
def mvIsotopy (d e : MVDiagram) : Prop :=
  ∃ h : Set.Icc (0 : ℝ) 1 → (MVPlane ≃ₜ MVPlane),
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × MVPlane => h p.1 p.2) ∧
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × MVPlane => (h p.1).symm p.2) ∧
    h ⟨0, by norm_num⟩ = Homeomorph.refl MVPlane ∧
    let finish := h ⟨1, by norm_num⟩
    finish '' mvTrace (mvClosedEdges d.vertices) = mvTrace (mvClosedEdges e.vertices) ∧
    ∀ p, e.label (finish p) = d.label p

/-- The two paths are traversed consecutively. Each shared endpoint is listed once. -/
def mvJoin (rest arc : List MVPlane) : List MVPlane :=
  rest.dropLast ++ arc.dropLast

def mvCuts (rest arc : List MVPlane) : Prop :=
  2 ≤ rest.length ∧ 2 ≤ arc.length ∧
    rest.getLast? = arc.head? ∧ arc.getLast? = rest.head?

def mvArcHasType (d : MVDiagram) (arc : List MVPlane) (color : MVType) : Prop :=
  ∀ p ∈ mvTrace (mvPathEdges arc), ∀ crossing, d.label p = some crossing → crossing = color

/-- Replace an arc whose crossings are all of one type by another arc of that type.
The unchanged portion keeps the labels at all its own double points. -/
def mvDetour (d e : MVDiagram) : Prop :=
  ∃ (rest oldArc newArc : List MVPlane) (color : MVType),
    mvCuts rest oldArc ∧ mvCuts rest newArc ∧
    d.vertices = mvJoin rest oldArc ∧ e.vertices = mvJoin rest newArc ∧
    mvArcHasType d oldArc color ∧ mvArcHasType e newArc color ∧
    ∀ p, mvDoublePoint (mvPathEdges rest) p → d.label p = e.label p

def mvStep (d e : MVDiagram) : Prop :=
  d.Valid ∧ e.Valid ∧ (mvIsotopy d e ∨ mvDetour d e)

/-- Figure 11 with specified labels at the upper left, upper right and lower crossings. -/
noncomputable def mvFigure11 (left right bottom : MVType) : MVDiagram := by
  classical
  exact {
    vertices := [(-4, 1), (4, 1), (2, -5), (-4, 4), (4, 4), (-2, -5)]
    label := fun p =>
      if p = (-2, 1) then some left
      else if p = (2, 1) then some right
      else if p = (0, -2) then some bottom
      else none
  }

/-- Kauffman, Mukherjee and Vojtěchovský, Problem 3.2 in arXiv:2504.09368v1. -/
def wishpool_target_prop : Prop :=
  Relation.EqvGen mvStep (mvFigure11 0 0 0) (mvFigure11 0 1 2)
