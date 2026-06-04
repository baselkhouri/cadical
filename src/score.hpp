#ifndef _score_hpp_INCLUDED
#define _score_hpp_INCLUDED

namespace CaDiCaL {

/*------------------------------------------------------------------------*/

// Partition range for IPR pruning.  Each variable carries a range [min,max]
// of partition ids it has been seen in.  Variables spanning multiple
// partitions (non-singleton ranges) become IPR candidate variables.

static const unsigned PART_UNDEF = 0xFFFFu;

class Partition {
  unsigned m_min : 16, m_max : 16;

public:
  Partition () : m_min (PART_UNDEF), m_max (PART_UNDEF) {}
  Partition (unsigned c) : m_min (c), m_max (c) {}
  Partition (unsigned min, unsigned max) : m_min (min), m_max (max) {}

  bool undef () const { return m_min == PART_UNDEF; }
  void reset () { m_min = m_max = PART_UNDEF; }
  bool singleton () const { return m_min == m_max; }
  bool touches (unsigned np) const { return np >= m_min && np <= m_max; }

  void join (unsigned np) {
    if (np == PART_UNDEF)
      return;
    if (undef ())
      m_min = m_max = np;
    else if (np > m_max)
      m_max = np;
    else if (np < m_min)
      m_min = np;
  }
  void join (const Partition &o) {
    if (o.undef ())
      return;
    join (o.min ());
    join (o.max ());
  }

  unsigned min () const { return m_min; }
  unsigned max () const { return m_max; }

  bool operator== (const Partition &o) const {
    return m_min == o.m_min && m_max == o.m_max;
  }
  bool operator!= (const Partition &o) const { return !(*this == o); }
};

/*------------------------------------------------------------------------*/

struct score_smaller {
  Internal *internal;
  score_smaller (Internal *i) : internal (i) {}
  bool operator() (unsigned a, unsigned b);
};

typedef heap<score_smaller> ScoreSchedule;

} // namespace CaDiCaL

#endif
