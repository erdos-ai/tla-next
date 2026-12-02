interface Deviation {
  module: string;
  id: number;
  source: string;
  reason: string;
}

const DEVIATIONS: Deviation[] = [];

export const getDeviation = (module: string, id: number) => {
  const deviation = DEVIATIONS.find(
    (innerDeviation) => innerDeviation.module === module && innerDeviation.id === id,
  );
  return deviation && `tlapm ${deviation.source}: ${deviation.reason}`;
};
